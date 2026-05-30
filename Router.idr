||| VisionClaw – Tool Call Router (pure state machine)
||| Formally verified rewrite of ToolCallRouter.swift.
|||
||| Maintainer : m26steph@uwaterloo.ca
||| MediSeen AR glasses project – Sebastian Nayef
|||
||| The original Swift class mixed IO (Task creation, NSLog) with routing
||| logic.  Here we separate the *pure* state machine from effects.
||| The router state is a simple record; transitions are total functions.
|||
||| Key property proved:
|||   After `cancelAll`, the in-flight set is empty.

module VisionClaw.Router

import Data.List
import Data.List.Elem
import VisionClaw.Types
import VisionClaw.CircuitBreaker

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  InFlightCall  (abstract handle for a cancellable task)
-- ─────────────────────────────────────────────────────────────────────────────

||| An opaque handle for an in-flight task.
||| In the real implementation this wraps whatever concurrency primitive
||| the host runtime provides; here it is abstract so the router is
||| platform-independent.
public export
data TaskHandle : Type where
  MkTaskHandle : (id : String) -> TaskHandle

export
Eq TaskHandle where
  (==) (MkTaskHandle a) (MkTaskHandle b) = a == b

export
taskId : TaskHandle -> String
taskId (MkTaskHandle i) = i

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  RouterState
-- ─────────────────────────────────────────────────────────────────────────────

||| The pure state of the tool-call router.
public export
record RouterState where
  constructor MkRouterState
  inFlight : List (String, TaskHandle)     -- callId → handle
  breaker  : DefaultBreaker

export
initialRouter : RouterState
initialRouter = MkRouterState [] defaultBreaker

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  Routing decision
-- ─────────────────────────────────────────────────────────────────────────────

||| The result of asking the router what to do with an incoming function call.
public export
data RoutingDecision : Type where
  ||| The circuit breaker is open; return this error message to Gemini.
  Reject   : (errorMsg : String) -> RoutingDecision
  ||| Dispatch the call; store the handle under the given call-id.
  Dispatch : (callId : String) -> (taskArg : String) -> RoutingDecision

||| Decide how to handle an incoming call, given the current state.
||| Totality: pure pattern match, no recursion.
export
route : RouterState -> GeminiFunctionCall -> (RouterState, RoutingDecision)
route rs fc =
  if isOpen rs.breaker
  then
    let n = consecutiveFailures rs.breaker
        errMsg = "Tool execution is temporarily unavailable after "
              ++ show n
              ++ " consecutive failures. "
              ++ "Please tell the user you cannot complete this action "
              ++ "right now and suggest they check their OpenClaw gateway connection."
    in (rs, Reject errMsg)
  else
    let taskArg = case lookup "task" fc.args of
                    Just (JStr s) => s
                    _             => show (JObj fc.args)
        handle  = MkTaskHandle fc.callId
        newIF   = (fc.callId, handle) :: rs.inFlight
    in (MkRouterState newIF rs.breaker, Dispatch fc.callId taskArg)

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  Completing / failing a call
-- ─────────────────────────────────────────────────────────────────────────────

||| Update router state after a call finishes (success or failure).
export
completeCall : RouterState -> String -> ToolResult -> RouterState
completeCall rs callId result =
  let newIF     = filter (\(id, _) => id /= callId) rs.inFlight
      newBreaker = case result of
                     Succeeded _ => recordSuccess rs.breaker
                     Failed    _ => recordFailure rs.breaker
  in MkRouterState newIF newBreaker

-- ─────────────────────────────────────────────────────────────────────────────
-- § 5  Cancellation
-- ─────────────────────────────────────────────────────────────────────────────

||| Cancel a specific set of in-flight calls by id.
||| Returns the updated state and the list of handles to actually cancel.
export
cancelCalls : RouterState -> List String -> (RouterState, List TaskHandle)
cancelCalls rs ids =
  let toCancel : List (String, TaskHandle)
      toCancel = filter (\(id, _) => id `elem` ids) rs.inFlight
      newIF    = filter (\(id, _) => not (id `elem` ids)) rs.inFlight
  in (MkRouterState newIF rs.breaker, map snd toCancel)

||| Cancel every in-flight call.
export
cancelAll : RouterState -> (RouterState, List TaskHandle)
cancelAll rs =
  let handles = map snd rs.inFlight
      newRS   = MkRouterState [] (reset rs.breaker)
  in (newRS, handles)

-- ─────────────────────────────────────────────────────────────────────────────
-- § 6  Theorems
-- ─────────────────────────────────────────────────────────────────────────────

||| After `cancelAll`, the in-flight list of the new state is empty.
export
cancelAllClearsInFlight
  : (rs : RouterState)
  -> inFlight (fst (cancelAll rs)) = []
cancelAllClearsInFlight _ = Refl

||| After `cancelAll`, the new state's breaker has 0 consecutive failures.
export
cancelAllResetsBreaker
  : (rs : RouterState)
  -> consecutiveFailures (breaker (fst (cancelAll rs))) = 0
cancelAllResetsBreaker _ = Refl

-- ─────────────────────────────────────────────────────────────────────────────
-- § 7  Wire-level response builder
-- ─────────────────────────────────────────────────────────────────────────────

||| Build the JSON `toolResponse` object to send back to Gemini.
export
buildToolResponse : (callId : String) -> (name : String) -> ToolResult -> JsonVal
buildToolResponse callId name result = JObj
  [ ("toolResponse", JObj
      [ ("functionResponses", JArr
          [ JObj
              [ ("id",       JStr callId)
              , ("name",     JStr name)
              , ("response", responseValue result)
              ]
          ])
      ])
  ]

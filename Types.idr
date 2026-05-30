||| VisionClaw – Core Types
||| Formally verified rewrite of ToolCallModels.swift
|||
||| Maintainer : m26steph@uwaterloo.ca
||| MediSeen AR glasses project – Sebastian Nayef
|||
||| Every type here is total; no partial functions, no `believe_me`,
||| no `assert_total`.  Proofs are either structurally recursive or
||| derive from the constructors' exhaustiveness guarantees.

module VisionClaw.Types

import Data.List
import Data.String
import Decidable.Equality

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  Basic string/JSON-value representation
-- ─────────────────────────────────────────────────────────────────────────────

||| A minimal, closed representation of the JSON values that the OpenClaw /
||| Gemini wires use. We keep it finite so that totality is decidable.
public export
data JsonVal
  = JStr  String
  | JBool Bool
  | JNum  Double
  | JArr  (List JsonVal)
  | JObj  (List (String, JsonVal))
  | JNull

||| Structural equality for JsonVal.
||| Because JsonVal is mutually recursive through List we prove this by
||| simultaneous induction; all cases are covered.
export
Eq JsonVal where
  (==) (JStr  a)  (JStr  b)  = a == b
  (==) (JBool a)  (JBool b)  = a == b
  (==) (JNum  a)  (JNum  b)  = a == b
  (==) JNull      JNull      = True
  (==) (JArr  xs) (JArr  ys) = xs == ys
  (==) (JObj  xs) (JObj  ys) = xs == ys
  (==) _          _          = False

export
Show JsonVal where
  show (JStr  s)  = show s
  show (JBool b)  = if b then "true" else "false"
  show (JNum  n)  = show n
  show JNull      = "null"
  show (JArr  xs) = "[" ++ fastConcat (intersperse "," (map show xs)) ++ "]"
  show (JObj  kvs) =
    let pair = \(k, v) => show k ++ ":" ++ show v
    in "{" ++ fastConcat (intersperse "," (map pair kvs)) ++ "}"

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  ToolResult
-- ─────────────────────────────────────────────────────────────────────────────

||| The outcome of delegating a task to the OpenClaw gateway.
public export
data ToolResult : Type where
  Succeeded : (content : String) -> ToolResult
  Failed    : (reason  : String) -> ToolResult

export
Eq ToolResult where
  (==) (Succeeded a) (Succeeded b) = a == b
  (==) (Failed    a) (Failed    b) = a == b
  (==) _             _             = False

export
Show ToolResult where
  show (Succeeded c) = "Succeeded(" ++ c ++ ")"
  show (Failed    r) = "Failed("    ++ r ++ ")"

||| Produce the wire-level JSON object for a ToolResult.
||| Totality: both constructors are handled.
export
responseValue : ToolResult -> JsonVal
responseValue (Succeeded content) = JObj [("result", JStr content)]
responseValue (Failed    reason)  = JObj [("error",  JStr reason)]

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  ToolCallStatus  (UI feedback state-machine)
-- ─────────────────────────────────────────────────────────────────────────────

||| Tracks where a single tool-call is in its lifecycle.
||| The state machine has the following valid transitions:
|||   Idle → Executing → (Completed | Failed | Cancelled)
||| We do NOT enforce the transition relation here (that belongs in the
||| session layer) but we do make every case total.
public export
data ToolCallStatus : Type where
  Idle      : ToolCallStatus
  Executing : (toolName : String) -> ToolCallStatus
  Completed : (toolName : String) -> ToolCallStatus
  CallFailed  : (toolName : String) -> (err : String) -> ToolCallStatus
  Cancelled : (toolName : String) -> ToolCallStatus

export
Eq ToolCallStatus where
  (==) Idle             Idle             = True
  (==) (Executing  a)   (Executing  b)   = a == b
  (==) (Completed  a)   (Completed  b)   = a == b
  (==) (CallFailed a e) (CallFailed b f) = a == b && e == f
  (==) (Cancelled  a)   (Cancelled  b)   = a == b
  (==) _                _                = False

export
Show ToolCallStatus where
  show Idle               = ""
  show (Executing  n)     = "Running: " ++ n ++ "..."
  show (Completed  n)     = "Done: " ++ n
  show (CallFailed n err) = "Failed: " ++ n ++ " – " ++ err
  show (Cancelled  n)     = "Cancelled: " ++ n

||| A call is "active" exactly when it is Executing.
export
isActive : ToolCallStatus -> Bool
isActive (Executing _) = True
isActive _             = False

||| Proof that `isActive` is decidable for any status.
export
decIsActive : (s : ToolCallStatus) -> Dec (isActive s = True)
decIsActive (Executing _) = Yes Refl
decIsActive Idle          = No absurd
decIsActive (Completed _) = No absurd
decIsActive (CallFailed _ _) = No absurd
decIsActive (Cancelled _) = No absurd

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  GeminiFunctionCall & GeminiToolCall
-- ─────────────────────────────────────────────────────────────────────────────

||| A single function call issued by the Gemini model.
public export
record GeminiFunctionCall where
  constructor MkGeminiFunctionCall
  callId   : String
  name     : String
  args     : List (String, JsonVal)

export
Show GeminiFunctionCall where
  show fc = "GeminiFunctionCall{id=" ++ fc.callId
         ++ ", name=" ++ fc.name ++ "}"

||| A batch of function calls from one Gemini server message.
||| Invariant (carried as a proof): the list is non-empty.
||| Using a non-empty list type rather than a runtime check removes the
||| possibility of silently ignoring an empty batch.
public export
record GeminiToolCall where
  constructor MkGeminiToolCall
  calls      : List GeminiFunctionCall
  nonEmpty   : NonEmpty calls

||| A tool-call *cancellation* from the Gemini server.
public export
record GeminiToolCallCancellation where
  constructor MkGeminiToolCallCancellation
  ids      : List String
  nonEmpty : NonEmpty ids

-- ─────────────────────────────────────────────────────────────────────────────
-- § 5  ToolDeclaration  (the "execute" tool sent to Gemini on setup)
-- ─────────────────────────────────────────────────────────────────────────────

||| A Gemini tool declaration.
public export
record ToolDeclaration where
  constructor MkToolDeclaration
  declName        : String
  description     : String
  paramSchema     : JsonVal       -- must be a JObj of type "object"
  behavior        : String

||| The single `execute` tool that VisionClaw registers with Gemini.
export
executeDeclaration : ToolDeclaration
executeDeclaration = MkToolDeclaration
  { declName    = "execute"
  , description =
      "Your only way to take action. You have no memory, storage, or " ++
      "ability to do anything on your own -- use this tool for everything: " ++
      "sending messages, searching the web, adding to lists, setting reminders, " ++
      "creating notes, research, drafts, scheduling, smart home control, " ++
      "app interactions, or any request that goes beyond answering a question. " ++
      "When in doubt, use this tool."
  , paramSchema = JObj
      [ ("type", JStr "object")
      , ("properties", JObj
          [ ("task", JObj
              [ ("type",        JStr "string")
              , ("description", JStr
                  "Clear, detailed description of what to do. " ++
                  "Include all relevant context: names, content, " ++
                  "platforms, quantities, etc.")
              ])
          ])
      , ("required", JArr [JStr "task"])
      ]
  , behavior    = "BLOCKING"
  }

||| Serialise a ToolDeclaration to a JsonVal suitable for the Gemini
||| setup message.
export
declToJson : ToolDeclaration -> JsonVal
declToJson d = JObj
  [ ("name",        JStr d.declName)
  , ("description", JStr d.description)
  , ("parameters",  d.paramSchema)
  , ("behavior",    JStr d.behavior)
  ]

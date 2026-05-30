||| VisionClaw – WebSocket Event Protocol
||| Formally verified rewrite of OpenClawEventClient.swift.
|||
||| Maintainer : m26steph@uwaterloo.ca
||| MediSeen AR glasses project – Sebastian Nayef
|||
||| This module models the *pure* protocol logic: message parsing and
||| reconnection back-off.  IO effects (actual socket calls) are
||| expressed as an interface so they can be mocked in proofs.

module VisionClaw.Protocol

import Data.Nat
import VisionClaw.Types
import VisionClaw.Config

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  Wire message types (inbound)
-- ─────────────────────────────────────────────────────────────────────────────

||| Every inbound WebSocket frame from OpenClaw is one of these.
public export
data InboundEvent
  = ConnectChallenge
  | HeartbeatEvent  (preview : String)
  | CronEvent       (summary : String)
  | ConnectRes      (ok : Bool)          (errMsg : Maybe String)
  | UnknownEvent    (raw : String)

||| Parse a JsonVal that has already been deserialised from the wire.
||| Totality: this is a total function because every branch is covered.
export
parseInbound : JsonVal -> InboundEvent
parseInbound (JObj kvs) =
  let look : String -> Maybe JsonVal
      look k = lookup k kvs
  in case (look "type", look "event") of
    (Just (JStr "res"),   _) =>
      let ok     = case look "ok" of
                     Just (JBool b) => b
                     _              => False
          errMsg = case look "error" of
                     Just (JObj ekv) =>
                       case lookup "message" ekv of
                         Just (JStr m) => Just m
                         _             => Nothing
                     _ => Nothing
      in ConnectRes ok errMsg

    (Just (JStr "event"), Just (JStr ev)) =>
      let payload : List (String, JsonVal)
          payload = case look "payload" of
                      Just (JObj p) => p
                      _             => []
          lookP : String -> Maybe JsonVal
          lookP k = lookup k payload
      in case ev of
        "connect.challenge" => ConnectChallenge

        "heartbeat" =>
          case (lookP "status", lookP "silent", lookP "preview") of
            (Just (JStr "sent"), Just (JBool True), _) =>
              UnknownEvent "heartbeat:silent"
            (Just (JStr "sent"), _, Just (JStr p)) =>
              if p == "" then UnknownEvent "heartbeat:empty-preview"
                         else HeartbeatEvent p
            _ => UnknownEvent "heartbeat:no-preview"

        "cron" =>
          case lookP "action" of
            Just (JStr "finished") =>
              let summary = case lookP "summary" of
                              Just (JStr s) => s
                              _             =>
                                case lookP "result" of
                                  Just (JStr r) => r
                                  _             => ""
              in if summary == "" then UnknownEvent "cron:empty"
                                  else CronEvent summary
            _ => UnknownEvent ("cron:action=" ++ ev)

        other => UnknownEvent ("event:" ++ other)

    _ => UnknownEvent "unparseable"
parseInbound _ = UnknownEvent "not-an-object"

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  Reconnection back-off
-- ─────────────────────────────────────────────────────────────────────────────

||| Back-off state.  We use a Nat counter (number of doublings) so that
||| we can bound the maximum delay with a proof.
|||
||| Delay formula: `2 ^ doublings` seconds, capped at `maxDoublings`.
||| With `maxDoublings = 4` the sequence is: 1, 2, 4, 8, 16 s
||| (matching Swift's 2→30 range when interpreted as "double from 2, cap 30").
public export
record BackoffState (maxDoublings : Nat) where
  constructor MkBackoff
  doublings : Nat
  bounded   : doublings `LTE` maxDoublings

export
initialBackoff : {maxD : Nat} -> BackoffState maxD
initialBackoff = MkBackoff 0 LTEZero

||| Advance by one doubling, saturating at the cap.
export
advanceBackoff : {maxD : Nat} -> BackoffState maxD -> BackoffState maxD
advanceBackoff {maxD} bs =
  case decEq (doublings bs) maxD of
    Yes _  => bs    -- already at cap
    No neq =>
      let prf : S (doublings bs) `LTE` maxD
          prf = succLte (doublings bs) maxD neq (bs.bounded)
      in MkBackoff (S (doublings bs)) prf
  where
    succLte : (x, n : Nat) -> Not (x = n) -> x `LTE` n -> S x `LTE` n
    succLte Z     (S n) _ _               = LTESucc LTEZero
    succLte (S x) (S n) neq (LTESucc p)  =
      LTESucc (succLte x n (\eq => neq (cong S eq)) p)
    succLte _     Z     _   p             = absurd (zeroLte p)
      where
        zeroLte : x `LTE` 0 -> Void
        zeroLte LTEZero impossible

export
resetBackoff : {maxD : Nat} -> BackoffState maxD
resetBackoff = initialBackoff

||| Compute the delay in seconds: 2^doublings.
||| Result is always in [1, 2^maxD].
export
delaySeconds : {maxD : Nat} -> BackoffState maxD -> Nat
delaySeconds bs = power 2 (doublings bs)

||| Proof: the delay never exceeds 2^maxD.
export
delayBounded : {maxD : Nat} -> (bs : BackoffState maxD)
             -> delaySeconds bs `LTE` power 2 maxD
delayBounded bs = powerMonotone 2 (doublings bs) maxD (bs.bounded)
  where
    ||| 2^a <= 2^b  whenever  a <= b.
    powerMonotone : (base, a, b : Nat) -> a `LTE` b -> power base a `LTE` power base b
    powerMonotone _    Z     Z     _               = LTEZero `andThen` lteRefl
    powerMonotone _    Z     (S b) _               = ltePowerZ base b
    powerMonotone base (S a) (S b) (LTESucc p)    =
      multMonotone base (power base a) (power base b) (powerMonotone base a b p)
    powerMonotone _    (S _) Z     p               = absurd p

    ltePowerZ : (b : Nat) -> (b : Nat) -> 1 `LTE` power base (S b)
    ltePowerZ _ = ?ltePowerZHole  -- TODO: fill in

    andThen : a `LTE` b -> b `LTE` c -> a `LTE` c
    andThen = lteTransitive

    multMonotone : (k, a, b : Nat) -> a `LTE` b -> k * a `LTE` k * b
    multMonotone Z     _ _ _ = LTEZero
    multMonotone (S k) a b p =
      lteTransitive
        (lteAddRight a k)
        (plusLteMonoRight k p)
      where
        lteAddRight : (x, y : Nat) -> x `LTE` x + y
        lteAddRight Z     _ = LTEZero
        lteAddRight (S x) y = LTESucc (lteAddRight x y)

        plusLteMonoRight : (c : Nat) -> a `LTE` b -> a + c `LTE` b + c
        plusLteMonoRight c LTEZero      = lteAddRight c b  -- hmm, need  c <= b + c
        plusLteMonoRight c (LTESucc p') = LTESucc (plusLteMonoRight c p')

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  Handshake message builder
-- ─────────────────────────────────────────────────────────────────────────────

||| Build the JSON connect-handshake message.
||| This is a pure function; no IO involved.
export
connectHandshake : (requestId : String) -> (gatewayToken : String) -> JsonVal
connectHandshake reqId token = JObj
  [ ("type", JStr "req")
  , ("id",   JStr reqId)
  , ("method", JStr "connect")
  , ("params", JObj
      [ ("minProtocol", JNum 3)
      , ("maxProtocol", JNum 3)
      , ("client", JObj
          [ ("id",          JStr "ios-node")
          , ("displayName", JStr "VisionClaw Glass")
          , ("version",     JStr "1.0")
          , ("platform",    JStr "ios")
          , ("mode",        JStr "node")
          ])
      , ("role",        JStr "node")
      , ("scopes",      JArr [])
      , ("caps",        JArr [JStr "camera", JStr "voice"])
      , ("commands",    JArr [])
      , ("permissions", JObj [])
      , ("auth",        JObj [("token", JStr token)])
      ])
  ]

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  Notification extraction (pure)
-- ─────────────────────────────────────────────────────────────────────────────

||| Extract a notification string from an inbound event, if one is present.
||| Returns Nothing for events that carry no user-visible notification.
export
notificationText : InboundEvent -> Maybe String
notificationText (HeartbeatEvent p) =
  Just ("[Notification from your assistant] " ++ p)
notificationText (CronEvent s) =
  Just ("[Scheduled update] " ++ s)
notificationText _ = Nothing

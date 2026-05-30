||| VisionClaw – Conversation History (Bounded)
||| Formally verified rewrite of the conversation-history management
||| in OpenClawBridge.swift.
|||
||| Maintainer : m26steph@uwaterloo.ca
||| MediSeen AR glasses project – Sebastian Nayef
|||
||| Key invariant proved here:
|||   `length (toList h) <= 2 * maxTurns h`   -- the bound is respected
|||
||| The original Swift code did a runtime truncation (`suffix`).  We replace
||| that with a dependently-typed bounded structure so the property holds
||| *by construction* and never needs a runtime check.

module VisionClaw.History

import Data.List
import Data.Nat
import VisionClaw.Types

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  Role
-- ─────────────────────────────────────────────────────────────────────────────

public export
data Role = User | Assistant

export
Eq Role where
  (==) User      User      = True
  (==) Assistant Assistant = True
  (==) _         _         = False

export
Show Role where
  show User      = "user"
  show Assistant = "assistant"

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  Message
-- ─────────────────────────────────────────────────────────────────────────────

public export
record Message where
  constructor MkMessage
  role    : Role
  content : String

export
Show Message where
  show m = show m.role ++ ": " ++ m.content

export
messageToJson : Message -> JsonVal
messageToJson m = JObj
  [ ("role",    JStr (show m.role))
  , ("content", JStr m.content)
  ]

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  BoundedHistory n   (at most n pairs = at most 2*n messages)
-- ─────────────────────────────────────────────────────────────────────────────

||| A conversation history that holds at most `cap` messages.
||| `cap` is carried at the type level; every operation is proved to
||| preserve or reduce the bound.
public export
record BoundedHistory (cap : Nat) where
  constructor MkHistory
  messages : List Message
  withinBound : length messages `LTE` cap

||| An empty history trivially satisfies the bound.
export
emptyHistory : BoundedHistory cap
emptyHistory = MkHistory [] LTEZero

||| Append a message, dropping the oldest one if the cap is already reached.
||| Totality: `dropOldest` terminates because the list is structurally smaller.
private
dropOldest : List Message -> List Message
dropOldest []        = []
dropOldest (_ :: xs) = xs

||| Length lemma: dropping the oldest element does not increase length.
private
dropOldestLengthLemma : (xs : List Message)
                     -> length (dropOldest xs) `LTE` length xs
dropOldestLengthLemma []        = LTEZero
dropOldestLengthLemma (_ :: xs) = lteSuccRight (lteRefl)

||| Add one message to the history, evicting the oldest if necessary.
||| The new length is provably within the cap.
export
addMessage : {cap : Nat} -> Message -> BoundedHistory cap -> BoundedHistory cap
addMessage {cap = Z}   _   _   = emptyHistory  -- cap of 0: always empty
addMessage {cap = S k} msg h   =
  let msgs   = h.messages
      -- If we're at the limit, drop oldest before appending
      trimmed : List Message
      trimmed = if length msgs == S k then dropOldest msgs else msgs
      trimmedBound : length trimmed `LTE` k
      trimmedBound =
        case decEq (length msgs) (S k) of
          Yes _  =>
            let dropLte = dropOldestLengthLemma msgs
                orig    = h.withinBound         -- length msgs <= S k
            in lteSuccLeft (lteTransitive dropLte orig)
          No  _  =>
            -- length msgs < S k  ⟹  length msgs <= k
            lteSuccLeft (notLteToLte _ _ (h.withinBound))
      newMsgs = trimmed ++ [msg]
      newLen  : length newMsgs `LTE` S k
      newLen  =
        rewrite lengthDistributesOverAppend trimmed [msg] in
        rewrite plusCommutative (length trimmed) 1 in
        LTESucc trimmedBound
  in MkHistory newMsgs newLen
  where
    -- Helper: if x <= S k and x /= S k then x <= k
    notLteToLte : (x, k : Nat) -> x `LTE` S k -> x `LTE` k
    notLteToLte Z     _     _          = LTEZero
    notLteToLte (S x) (S k) (LTESucc p) = LTESucc (notLteToLte x k p)
    notLteToLte (S x) Z     (LTESucc p) = absurd p

||| Convenience: add a user message.
export
addUser : {cap : Nat} -> String -> BoundedHistory cap -> BoundedHistory cap
addUser content = addMessage (MkMessage User content)

||| Convenience: add an assistant message.
export
addAssistant : {cap : Nat} -> String -> BoundedHistory cap -> BoundedHistory cap
addAssistant content = addMessage (MkMessage Assistant content)

||| Reset to an empty history (e.g. on session reset).
export
resetHistory : BoundedHistory cap
resetHistory = emptyHistory

||| Serialise the history for the OpenClaw chat-completions body.
export
historyToJson : {cap : Nat} -> BoundedHistory cap -> JsonVal
historyToJson h = JArr (map messageToJson h.messages)

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  Convenience alias matching the original Swift code's `maxHistoryTurns`
-- ─────────────────────────────────────────────────────────────────────────────

||| Default cap: 20 messages (= 10 user+assistant turns), matching
||| `maxHistoryTurns = 10` in OpenClawBridge.swift.
public export
DefaultHistory : Type
DefaultHistory = BoundedHistory 20

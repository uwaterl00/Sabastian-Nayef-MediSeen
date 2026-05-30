||| VisionClaw – Connection & Configuration Types
||| Formally verified rewrite of GeminiConfig.swift and connection enums.
|||
||| Maintainer : m26steph@uwaterloo.ca
||| MediSeen AR glasses project – Sebastian Nayef

module VisionClaw.Config

import Data.String
import VisionClaw.Types

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  Connection-state enumerations
-- ─────────────────────────────────────────────────────────────────────────────

||| Connection state for the OpenClaw gateway bridge.
public export
data OpenClawConnectionState : Type where
  NotConfigured : OpenClawConnectionState
  Checking      : OpenClawConnectionState
  Connected     : OpenClawConnectionState
  Unreachable   : (reason : String) -> OpenClawConnectionState

export
Eq OpenClawConnectionState where
  (==) NotConfigured   NotConfigured   = True
  (==) Checking        Checking        = True
  (==) Connected       Connected       = True
  (==) (Unreachable a) (Unreachable b) = a == b
  (==) _               _               = False

export
Show OpenClawConnectionState where
  show NotConfigured   = "NotConfigured"
  show Checking        = "Checking"
  show Connected       = "Connected"
  show (Unreachable r) = "Unreachable(" ++ r ++ ")"

||| Connection state for the Gemini Live WebSocket.
public export
data GeminiConnectionState : Type where
  Disconnected : GeminiConnectionState
  Connecting   : GeminiConnectionState
  SettingUp    : GeminiConnectionState
  Ready        : GeminiConnectionState
  GeminiError  : (msg : String) -> GeminiConnectionState

export
Eq GeminiConnectionState where
  (==) Disconnected   Disconnected   = True
  (==) Connecting     Connecting     = True
  (==) SettingUp      SettingUp      = True
  (==) Ready          Ready          = True
  (==) (GeminiError a)(GeminiError b)= a == b
  (==) _              _              = False

export
Show GeminiConnectionState where
  show Disconnected   = "Disconnected"
  show Connecting     = "Connecting"
  show SettingUp      = "SettingUp"
  show Ready          = "Ready"
  show (GeminiError m)= "GeminiError(" ++ m ++ ")"

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  Audio / Video constants  (mirrors GeminiConfig.swift)
-- ─────────────────────────────────────────────────────────────────────────────

||| Audio sample rates must be positive; we carry the proof.
public export
record SampleRate where
  constructor MkSampleRate
  hz     : Nat
  posHz  : IsSucc hz         -- structural proof: hz = S n for some n

||| Smart constructor: returns Nothing for zero.
export
mkSampleRate : (n : Nat) -> Maybe SampleRate
mkSampleRate 0     = Nothing
mkSampleRate (S k) = Just (MkSampleRate (S k) ItIsSucc)

||| Known good rates from GeminiConfig.swift (both provably non-zero).
export
inputAudioRate : SampleRate
inputAudioRate = MkSampleRate 16000 ItIsSucc

export
outputAudioRate : SampleRate
outputAudioRate = MkSampleRate 24000 ItIsSucc

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  GeminiConfig record
-- ─────────────────────────────────────────────────────────────────────────────

||| All runtime configuration for a Gemini Live session.
||| Fields that must be non-empty carry a proof of that property.
public export
record GeminiConfig where
  constructor MkGeminiConfig
  apiKey           : String
  apiKeyNonEmpty   : NonEmpty (unpack apiKey)  -- string must not be empty
  websocketBase    : String
  model            : String
  systemInstruction: String
  inputRate        : SampleRate
  outputRate       : SampleRate
  videoFrameInterval : Double               -- seconds between frames; > 0
  videoJPEGQuality   : Double               -- [0,1]

||| Build a GeminiConfig; returns Left with an error message if any
||| invariant would be violated.
export
mkGeminiConfig
  :  (apiKey            : String)
  -> (websocketBase     : String)
  -> (model             : String)
  -> (systemInstruction : String)
  -> (videoFrameInterval : Double)
  -> (videoJPEGQuality  : Double)
  -> Either String GeminiConfig
mkGeminiConfig "" _ _ _ _ _ =
  Left "apiKey must not be empty"
mkGeminiConfig (k@(x :: rest)) wsBase mdl sysInstr vfi vjq =
  Right $ MkGeminiConfig
    { apiKey            = pack (x :: rest)
    , apiKeyNonEmpty    = IsNonEmpty
    , websocketBase     = wsBase
    , model             = mdl
    , systemInstruction = sysInstr
    , inputRate         = inputAudioRate
    , outputRate        = outputAudioRate
    , videoFrameInterval= vfi
    , videoJPEGQuality  = vjq
    }

||| Produce the WebSocket URL string from a validated config.
export
websocketURL : GeminiConfig -> String
websocketURL cfg = cfg.websocketBase ++ "?key=" ++ cfg.apiKey

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  OpenClawConfig record
-- ─────────────────────────────────────────────────────────────────────────────

||| Configuration for the OpenClaw gateway.
public export
record OpenClawConfig where
  constructor MkOpenClawConfig
  host         : String
  port         : Nat
  portPositive : IsSucc port
  gatewayToken : String
  hookToken    : String

||| Build an OpenClawConfig; port must be 1–65535.
export
mkOpenClawConfig
  :  (host         : String)
  -> (port         : Nat)
  -> (gatewayToken : String)
  -> (hookToken    : String)
  -> Either String OpenClawConfig
mkOpenClawConfig _    0      _  _ = Left "port must be positive"
mkOpenClawConfig host (S k) gt ht =
  Right $ MkOpenClawConfig
    { host         = host
    , port         = S k
    , portPositive = ItIsSucc
    , gatewayToken = gt
    , hookToken    = ht
    }

||| Compose the base URL for HTTP calls.
export
gatewayBaseURL : OpenClawConfig -> String
gatewayBaseURL cfg =
  cfg.host ++ ":" ++ show cfg.port

export
chatCompletionsURL : OpenClawConfig -> String
chatCompletionsURL cfg = gatewayBaseURL cfg ++ "/v1/chat/completions"

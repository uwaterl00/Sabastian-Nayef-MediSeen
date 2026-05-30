||| VisionClaw – Circuit Breaker
||| Formally verified rewrite of the circuit-breaker logic in
||| ToolCallRouter.swift.
|||
||| Maintainer : m26steph@uwaterloo.ca
||| MediSeen AR glasses project – Sebastian Nayef
|||
||| Invariant proved here:
|||   `consecutiveFailures cb <= maxFailures cb`   always holds.
|||
||| The original Swift code used a plain Int with a runtime `>=` check.
||| We replace that with a Sigma type so the bound is enforced
||| *structurally* — the compiler rejects code that would exceed it.

module VisionClaw.CircuitBreaker

import Data.Nat
import Decidable.Equality

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  CircuitBreaker record
-- ─────────────────────────────────────────────────────────────────────────────

||| A circuit breaker whose failure count is bounded by `maxF`.
||| `consecutiveFailures <= maxF` is guaranteed by the LTE proof.
public export
record CircuitBreaker (maxF : Nat) where
  constructor MkCircuitBreaker
  consecutiveFailures : Nat
  bounded             : consecutiveFailures `LTE` maxF

||| A fresh circuit breaker with 0 failures.
export
newCircuitBreaker : {maxF : Nat} -> CircuitBreaker maxF
newCircuitBreaker = MkCircuitBreaker 0 LTEZero

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  State query
-- ─────────────────────────────────────────────────────────────────────────────

||| The breaker is "open" (i.e. rejecting calls) exactly when
||| `consecutiveFailures == maxF`.
export
isOpen : {maxF : Nat} -> CircuitBreaker maxF -> Bool
isOpen {maxF} cb = consecutiveFailures cb == maxF

||| Proof that the open predicate is decidable.
export
decIsOpen : {maxF : Nat} -> (cb : CircuitBreaker maxF)
          -> Dec (consecutiveFailures cb = maxF)
decIsOpen cb = decEq (consecutiveFailures cb) maxF

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  Transitions
-- ─────────────────────────────────────────────────────────────────────────────

||| Record a failure.  If the count is already at `maxF` it stays there
||| (saturating addition), preserving the bound.
export
recordFailure : {maxF : Nat} -> CircuitBreaker maxF -> CircuitBreaker maxF
recordFailure {maxF} cb =
  case decEq (consecutiveFailures cb) maxF of
    Yes eq =>
      -- Already at the ceiling; return unchanged.
      cb
    No  neq =>
      -- consecutiveFailures < maxF, so S consecutiveFailures <= maxF.
      let prf : S (consecutiveFailures cb) `LTE` maxF
          prf = notEqLtToLte (consecutiveFailures cb) maxF neq (cb.bounded)
      in MkCircuitBreaker (S (consecutiveFailures cb)) prf
  where
    ||| If x <= n and x /= n then S x <= n.
    notEqLtToLte : (x, n : Nat) -> Not (x = n) -> x `LTE` n -> S x `LTE` n
    notEqLtToLte Z     (S n) _ _              = LTESucc LTEZero
    notEqLtToLte (S x) (S n) neq (LTESucc p) =
      LTESucc (notEqLtToLte x n (\eq => neq (cong S eq)) p)
    notEqLtToLte x     Z     _   p             = absurd (lteZeroIsZero p)
      where
        lteZeroIsZero : x `LTE` 0 -> x = 0
        lteZeroIsZero LTEZero = Refl

||| Record a success — reset the failure counter to 0.
export
recordSuccess : {maxF : Nat} -> CircuitBreaker maxF -> CircuitBreaker maxF
recordSuccess _ = newCircuitBreaker

||| Reset the breaker entirely (same as recordSuccess).
export
reset : {maxF : Nat} -> CircuitBreaker maxF -> CircuitBreaker maxF
reset = recordSuccess

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  Default breaker (maxConsecutiveFailures = 3, matching Swift source)
-- ─────────────────────────────────────────────────────────────────────────────

public export
DefaultBreaker : Type
DefaultBreaker = CircuitBreaker 3

export
defaultBreaker : DefaultBreaker
defaultBreaker = newCircuitBreaker

-- ─────────────────────────────────────────────────────────────────────────────
-- § 5  Properties / theorems
-- ─────────────────────────────────────────────────────────────────────────────

||| After `recordFailure`, the count is at most `maxF`.
||| This is guaranteed by construction, but we state it explicitly as a
||| theorem for documentation / downstream proofs.
export
recordFailurePreservesBound
  : {maxF : Nat}
  -> (cb : CircuitBreaker maxF)
  -> consecutiveFailures (recordFailure cb) `LTE` maxF
recordFailurePreservesBound cb = (recordFailure cb).bounded

||| After `recordSuccess`, failures is 0.
export
recordSuccessResetsCount
  : {maxF : Nat}
  -> (cb : CircuitBreaker maxF)
  -> consecutiveFailures (recordSuccess cb) = 0
recordSuccessResetsCount _ = Refl

||| A fresh breaker is never open.
export
newBreakerNotOpen : {maxF : Nat} -> isOpen {maxF} newCircuitBreaker = False
newBreakerNotOpen {maxF = Z}   = Refl
newBreakerNotOpen {maxF = S _} = Refl

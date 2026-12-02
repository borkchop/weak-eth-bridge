import CountKSat.Host
import ToTuring.Lib.Bool
import ToTuring.Lib.Int
import ToTuring.Lib.List1
import ToTuring.Lib.List1b
import ToTuring.Lib.List2
import ToTuring.Lib.List3
import ToTuring.Lib.Nat1
import ToTuring.Lib.Nat1b
import ToTuring.Lib.Nat2
import ToTuring.Lib.Table
import ToTuring.Lib.Unary
import ToTuring.Closure.Basic
import ToTuring.Closure.Cases
import ToTuring.Closure.Fold
import Mathlib
/-
Copyright 2026 borkchop. Licensed under the Apache License, Version 2.0 (see LICENSE).

This file contains, verbatim, definitions from openai/math (commit 3344da59991ed94f9ba711217b29c1d760badfa6,
file lean/ComparatorChallenges/MultitapeWeakETH.lean, lines 19-175), Copyright OpenAI, licensed under
the Apache License, Version 2.0. Modification: a closing `end OAI.Computability` was added so the
excerpt is a complete namespace block; nothing else in the excerpt was changed.

It also uses, as a dependency (not copied), the polynomial-time toolkit `Groundwork` and the theorem
`CountKSat.exists_tmW` from anthropics/formal-math (commit 487d55985d80f85f6b749248c513ec43eae38336,
directory eth/), Copyright Anthropic, PBC, licensed under the Apache License, Version 2.0.

It also contains the definitions of the Lean statement drafted for the Left to Solve problem proposal
"The Weak Exponential Time Hypothesis (Satisfiability Hypothesis)"
(lefttosolve2/open-math-agents pull request 167973).
-/

/-! ## OpenAI definitions, copied verbatim from openai/math@3344da5 lean/ComparatorChallenges/MultitapeWeakETH.lean (Apache-2.0). -/

namespace OAI.DepthThreeLowerBound

universe uS uK uGamma uQ

def runSteps {S : Type uS} (step : S → Option S) (n : ℕ) (c : Option S) : Option S :=
  (fun oc => oc.bind step)^[n] c

inductive HeadMove
  | left
  | stay
  | right

def HeadMove.apply {Γ : Type uGamma} [Inhabited Γ] : HeadMove → Turing.Tape Γ → Turing.Tape Γ
  | .left, t => t.move Turing.Dir.left
  | .stay, t => t
  | .right, t => t.move Turing.Dir.right

structure MultiTapeCfg (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) [Inhabited Γ] where
  q : Q
  tapes : K → Turing.Tape Γ

abbrev MultiTapeCode (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) :=
  Q → (K → Γ) → Option (Q × (K → Γ) × (K → HeadMove))

def multiTapeUpdate {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (c : MultiTapeCfg K Γ Q) (q : Q) (writes : K → Γ) (moves : K → HeadMove) :
    MultiTapeCfg K Γ Q :=
  ⟨q, fun k => (moves k).apply ((c.tapes k).write (writes k))⟩

def multiTapeStep {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (code : MultiTapeCode K Γ Q) (c : MultiTapeCfg K Γ Q) : Option (MultiTapeCfg K Γ Q) :=
  (code c.q (fun k => (c.tapes k).head)).map fun out =>
    multiTapeUpdate c out.1 out.2.1 out.2.2

structure FiniteMultiTapeMachine where
  K : Type
  [tapeFinite : Fintype K]
  [tapeDecidableEq : DecidableEq K]
  inputTape : K
  Γ : Type
  [alphabetInhabited : Inhabited Γ]
  [alphabetFinite : Fintype Γ]
  Q : Type
  [stateFinite : Fintype Q]
  initialState : Q
  inputSymbol : Bool → Γ
  input_injective : Function.Injective inputSymbol
  input_ne_blank : ∀ b, inputSymbol b ≠ default
  code : MultiTapeCode K Γ Q
  accept : Q → Bool

attribute [instance] FiniteMultiTapeMachine.tapeFinite
  FiniteMultiTapeMachine.tapeDecidableEq FiniteMultiTapeMachine.alphabetInhabited
  FiniteMultiTapeMachine.alphabetFinite FiniteMultiTapeMachine.stateFinite

namespace FiniteMultiTapeMachine

abbrev Cfg (M : FiniteMultiTapeMachine) := MultiTapeCfg M.K M.Γ M.Q

abbrev step (M : FiniteMultiTapeMachine) : M.Cfg → Option M.Cfg :=
  multiTapeStep M.code

def init (M : FiniteMultiTapeMachine) (input : List Bool) : M.Cfg :=
  ⟨M.initialState, fun k =>
    if k = M.inputTape then Turing.Tape.mk₁ (input.map M.inputSymbol)
    else Turing.Tape.mk₁ []⟩

end FiniteMultiTapeMachine

def MultiTapeHaltsIn (M : FiniteMultiTapeMachine) (input : List Bool)
    (output : Bool) (time : ℕ) : Prop :=
  ∃ k ≤ time, ∃ c : M.Cfg,
    runSteps M.step k (some (M.init input)) = some c ∧
    M.step c = none ∧ M.accept c.q = output

end OAI.DepthThreeLowerBound

namespace OAI.Algorithms.SubexponentialSAT.SAT

universe u

abbrev Assignment (V : Type u) := V → Bool

structure Literal (V : Type u) where
  «variable» : V
  positive : Bool
  deriving DecidableEq

abbrev Clause (V : Type u) := Finset (Literal V)
abbrev CNF (V : Type u) := Finset (Clause V)

variable {V : Type u}

def Literal.eval (a : Assignment V) (l : Literal V) : Bool :=
  a l.variable == l.positive

variable [DecidableEq V]

def Clause.eval (a : Assignment V) (C : Clause V) : Bool :=
  decide (∃ l ∈ C, l.eval a = true)

def CNF.eval (a : Assignment V) (F : CNF V) : Bool :=
  decide (∀ C ∈ F, C.eval a = true)

def Satisfiable (F : CNF V) : Prop := ∃ a : Assignment V, F.eval a = true

def WidthAtMost (k : ℕ) (F : CNF V) : Prop := ∀ C ∈ F, C.card ≤ k

end OAI.Algorithms.SubexponentialSAT.SAT

namespace OAI.Algorithms.SubexponentialSAT.Encoding

def encodeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def frame (bits : List Bool) : List Bool :=
  bits.foldr (fun b rest => true :: b :: rest) [false]

def encodeList {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (frame (enc a) ++ encodeList enc as)

def literalCode {n : ℕ} (l : SAT.Literal (Fin n)) : ℕ :=
  2 * l.variable.val + if l.positive then 1 else 0

def clauseNumbers {n : ℕ} (C : SAT.Clause (Fin n)) : List ℕ :=
  (C.image literalCode).sort (· ≤ ·)

def cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) : List (List ℕ) :=
  (F.image clauseNumbers).sort (· ≤ ·)

def encodeCNFBody {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeList (encodeList encodeNat) (cnfNumbers F)

def encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeNat n ++ encodeCNFBody F

end OAI.Algorithms.SubexponentialSAT.Encoding

namespace OAI.Computability

namespace MultitapeWeakETH

open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT

def PowerSavingDecision (answer : ∀ v, SAT.CNF (Fin v) → Bool) : Prop :=
  ∃ (η : ℝ) (C d : ℕ) (M : FiniteMultiTapeMachine), 0 < η ∧ η < 1 ∧
    ∀ v (formula : SAT.CNF (Fin v)), SAT.WidthAtMost 3 formula →
      ∃ t : ℕ, MultiTapeHaltsIn M (Encoding.encodeCNF formula) (answer v formula) t ∧
        (t : ℝ) ≤ (2 : ℝ) ^ (C * (v : ℝ) ^ (1 - η)) *
          (1 + v + (Encoding.encodeCNF formula).length : ℕ) ^ d

noncomputable def satAnswer (v : ℕ) (formula : SAT.CNF (Fin v)) : Bool := by
  classical exact decide (SAT.Satisfiable formula)

def WeakETH : Prop := ¬ PowerSavingDecision satAnswer

end MultitapeWeakETH

end OAI.Computability

/-! ## The site's statement definitions (statements/weak-exponential-time-hypothesis.lean, as drafted). -/

namespace OMA.S_weak_exponential_time_hypothesis

open Computability Turing

/-- Read a unary header `true^w false`; `none` if the string ends first. -/
def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: l => some (0, l)
  | true :: l => (readUnary l).map fun p => (p.1 + 1, p.2)

/-- Big-endian bits to a natural number. -/
def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- A literal: (polarity, variable index). The literal is true under `a` when `a index = polarity`. -/
abbrev Lit := Bool × ℕ

/-- Decode `1^w 0` followed by literals of `w + 1` bits each (polarity bit, then the `w`-bit index),
grouped three per clause. Strings that are not well formed decode to `none`. -/
def decode3CNF (x : List Bool) : Option (List (List Lit)) := do
  let (w, rest) ← readUnary x
  let chunks := rest.toChunks (w + 1)
  if rest ≠ [] ∧ (chunks.all fun c => c.length == w + 1) ∧ chunks.length % 3 = 0 then
    let lits : List Lit := chunks.map fun c => (c.headD false, bitsToNat c.tail)
    some (lits.toChunks 3)
  else if rest = [] then some [] else none

/-- The 3-SAT language on bitstrings: the string encodes a 3-CNF with a satisfying assignment. -/
def ThreeSAT (x : List Bool) : Prop :=
  ∃ F, decode3CNF x = some F ∧ ∃ a : ℕ → Bool, ∀ C ∈ F, ∃ l ∈ C, a l.2 = l.1

open Classical in
/-- The Boolean decision function of 3-SAT. -/
noncomputable def threeSATDec (x : List Bool) : Bool := decide (ThreeSAT x)

open Computability Turing

/-- The site's Weak ETH (the `main` statement of the proposal's Lean file). -/
def SiteWeakETH : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C : ℝ,
    ¬ ∃ h : TM2ComputableInTime id encodeBool threeSATDec,
      ∀ L : ℕ, (h.time L : ℝ) ≤ C * 2 ^ ((L : ℝ) ^ (1 - ε))

end OMA.S_weak_exponential_time_hypothesis
/-! # Stage A: the site's Weak ETH implies OpenAI's `WeakETH`, modulo one simulation hypothesis. -/

namespace WeakETHBridge

open OMA.S_weak_exponential_time_hypothesis OAI.DepthThreeLowerBound
open OAI.Algorithms.SubexponentialSAT OAI.Computability.MultitapeWeakETH
open Computability Turing Filter

/-- **Simulation hypothesis.** A deterministic multitape decider for OpenAI-encoded 3-SAT gives a
Mathlib `TM2` decider for the site's encoding with polynomial overhead: if `M` decides every
width-≤3 CNF on `v` variables within `T v ℓ` steps (`ℓ` = length of its OpenAI encoding, `T`
monotone), then some `TM2` machine decides the site's 3-SAT language within
`a · (T L (L+1)^3 + L + 1)^e` steps on inputs of length `L`. Behind this: renaming a site
formula to its occurring variables gives `v ≤ L` and OpenAI encoding length `≤ (L+1)^3`; the
re-encoding is polynomial time; and multitape machines are simulated on stacks with constant
overhead per step. -/
def SimulationHypothesis : Prop :=
  ∀ M : FiniteMultiTapeMachine, ∃ a e : ℕ, ∀ T : ℕ → ℕ → ℕ,
    (∀ v v' ℓ ℓ', v ≤ v' → ℓ ≤ ℓ' → T v ℓ ≤ T v' ℓ') →
    (∀ v (F : SAT.CNF (Fin v)), SAT.WidthAtMost 3 F →
      ∃ t ≤ T v (Encoding.encodeCNF F).length,
        MultiTapeHaltsIn M (Encoding.encodeCNF F) (satAnswer v F) t) →
    ∃ h : TM2ComputableInTime id encodeBool threeSATDec,
      ∀ L, h.time L ≤ a * (T L ((L + 1) ^ 3) + L + 1) ^ e

/-- Exponent growth: `A x^p + k log₂(x+2) ≤ x^q` eventually, for `0 < p < q`. -/
lemma eventually_exponent_le (A : ℝ) (hA : 0 ≤ A) (k : ℕ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∀ᶠ x : ℝ in atTop, A * x ^ p + k * Real.logb 2 (x + 2) ≤ x ^ q := by
  have hq : 0 < q := hp.trans hpq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- (1) A x^p ≤ x^q / 3
  have h1 : ∀ᶠ x : ℝ in atTop, A * x ^ p ≤ x ^ q / 3 := by
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually_ge_atTop (3 * (A + 1))
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx0.le _
    have : x ^ q = x ^ p * x ^ (q - p) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [this]; nlinarith
  -- (2) k log₂ x ≤ x^q / 3
  have h2 : ∀ᶠ x : ℝ in atTop, (k : ℝ) * (Real.log x / Real.log 2) ≤ x ^ q / 3 := by
    have hc : 0 < Real.log 2 / (3 * ((k : ℝ) + 1)) := by positivity
    have hlo := (isLittleO_log_rpow_atTop hq).def hc
    filter_upwards [hlo, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hxq : 0 ≤ x ^ q := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlogx, Real.norm_of_nonneg hxq] at hx
    have hk : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hlog2]
    calc (k : ℝ) * Real.log x ≤ ((k : ℝ) + 1) * (Real.log 2 / (3 * ((k : ℝ) + 1)) * x ^ q) :=
          mul_le_mul hk hx hlogx (by positivity)
      _ = x ^ q / 3 * Real.log 2 := by field_simp
  -- (3) k log₂ 3 ≤ x^q / 3
  have h3 : ∀ᶠ x : ℝ in atTop, (k : ℝ) * (Real.log 3 / Real.log 2) ≤ x ^ q / 3 := by
    have ht := (tendsto_rpow_atTop hq).eventually_ge_atTop (3 * ((k : ℝ) * (Real.log 3 / Real.log 2)))
    filter_upwards [ht] with x hx; linarith
  filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx3 hx
  have hlog : Real.logb 2 (x + 2) ≤ Real.log 3 / Real.log 2 + Real.log x / Real.log 2 := by
    rw [Real.logb, ← add_div]
    apply div_le_div_of_nonneg_right _ hlog2.le
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hlog hk0]

/-- The running-time function obtained from a power-saving multitape decider. -/
noncomputable def timeFn (η : ℝ) (C d : ℕ) (v ℓ : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((C : ℝ) * (v : ℝ) ^ (1 - η)) * (((1 + v + ℓ : ℕ) : ℝ)) ^ d⌉₊

lemma timeFn_mono (η : ℝ) (hη1 : η < 1) (C d : ℕ) :
    ∀ v v' ℓ ℓ', v ≤ v' → ℓ ≤ ℓ' → timeFn η C d v ℓ ≤ timeFn η C d v' ℓ' := by
  intro v v' ℓ ℓ' hv hℓ
  unfold timeFn
  apply Nat.ceil_mono
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg C)
    exact Real.rpow_le_rpow (Nat.cast_nonneg v) (by exact_mod_cast hv) (by linarith)
  · apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (by omega : 1 + v + ℓ ≤ 1 + v' + ℓ')

/-- Pointwise bound on the simulated running time. -/
lemma pointwise (η : ℝ) (hη1 : η < 1) (C d a e L : ℕ) :
    ((a * (timeFn η C d L ((L + 1) ^ 3) + L + 1) ^ e : ℕ) : ℝ) ≤
      a * 2 ^ e * (2 : ℝ) ^ ((e * C : ℕ) * (L : ℝ) ^ (1 - η)
        + (e * (3 * d + 1) : ℕ) * Real.logb 2 ((L : ℝ) + 2)) := by
  set X : ℝ := (2 : ℝ) ^ ((C : ℝ) * (L : ℝ) ^ (1 - η)) with hX
  set P : ℝ := (((1 + L + (L + 1) ^ 3 : ℕ) : ℝ)) ^ d with hP
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hL2 : (1 : ℝ) ≤ (L : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) L; linarith
  have hP1 : P ≤ ((L : ℝ) + 2) ^ (3 * d) := by
    rw [hP, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have := Nat.cast_nonneg (α := ℝ) L
    nlinarith [sq_nonneg (L : ℝ)]
  have hP0 : 0 ≤ P := by positivity
  have hceil : (timeFn η C d L ((L + 1) ^ 3) : ℝ) ≤ X * P + 1 := by
    unfold timeFn
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hpow1 : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ (3 * d) := one_le_pow₀ hL2
  have hbase : (timeFn η C d L ((L + 1) ^ 3) : ℝ) + L + 1 ≤ 2 * X * ((L : ℝ) + 2) ^ (3 * d + 1) := by
    have h1 : X * P ≤ X * ((L : ℝ) + 2) ^ (3 * d + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      calc P ≤ ((L : ℝ) + 2) ^ (3 * d) := hP1
        _ ≤ ((L : ℝ) + 2) ^ (3 * d + 1) := pow_le_pow_right₀ hL2 (by omega)
    have h2 : (L : ℝ) + 2 ≤ X * ((L : ℝ) + 2) ^ (3 * d + 1) := by
      rw [pow_succ]
      nlinarith [mul_le_mul hX1 hpow1 zero_le_one (by linarith)]
    linarith
  have hXe : X ^ e = (2 : ℝ) ^ ((e * C : ℕ) * (L : ℝ) ^ (1 - η)) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
  have hYe : (((L : ℝ) + 2) ^ (3 * d + 1)) ^ e =
      (2 : ℝ) ^ ((e * (3 * d + 1) : ℕ) * Real.logb 2 ((L : ℝ) + 2)) := by
    have hY : ((L : ℝ) + 2) = (2 : ℝ) ^ (Real.logb 2 ((L : ℝ) + 2)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    calc (((L : ℝ) + 2) ^ (3 * d + 1)) ^ e = ((L : ℝ) + 2) ^ (e * (3 * d + 1)) := by
          rw [← pow_mul, mul_comm]
      _ = ((2 : ℝ) ^ (Real.logb 2 ((L : ℝ) + 2))) ^ (e * (3 * d + 1)) := by
          nth_rewrite 1 [hY]; rfl
      _ = (2 : ℝ) ^ (Real.logb 2 ((L : ℝ) + 2) * ((e * (3 * d + 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = _ := by ring_nf
  have hexp : (2 * X * ((L : ℝ) + 2) ^ (3 * d + 1)) ^ e =
      2 ^ e * (2 : ℝ) ^ ((e * C : ℕ) * (L : ℝ) ^ (1 - η)
        + (e * (3 * d + 1) : ℕ) * Real.logb 2 ((L : ℝ) + 2)) := by
    rw [Real.rpow_add (by norm_num), mul_pow, mul_pow, hXe, hYe]; ring
  push_cast
  calc (a : ℝ) * ((timeFn η C d L ((L + 1) ^ 3) : ℝ) + L + 1) ^ e
      ≤ a * (2 * X * ((L : ℝ) + 2) ^ (3 * d + 1)) ^ e := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg a)
        exact pow_le_pow_left₀ (by positivity) hbase e
    _ = _ := by rw [hexp]; push_cast; ring

/-- For every `L`, the simulated running time is at most `K · 2^(L^(1-η/2))`. -/
lemma global_bound (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (C d a e : ℕ) :
    ∃ K : ℝ, ∀ L : ℕ, ((a * (timeFn η C d L ((L + 1) ^ 3) + L + 1) ^ e : ℕ) : ℝ) ≤
      K * 2 ^ ((L : ℝ) ^ (1 - η / 2)) := by
  have hev := eventually_exponent_le ((e * C : ℕ) : ℝ) (Nat.cast_nonneg _) (e * (3 * d + 1))
    (p := 1 - η) (q := 1 - η / 2) (by linarith) (by linarith)
  have hevN := tendsto_natCast_atTop_atTop.eventually hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevN
  set f : ℕ → ℝ := fun L => ((a * (timeFn η C d L ((L + 1) ^ 3) + L + 1) ^ e : ℕ) : ℝ) with hf
  refine ⟨(a : ℝ) * 2 ^ e + ∑ i ∈ Finset.range N, f i, fun L => ?_⟩
  have hg1 : (1 : ℝ) ≤ 2 ^ ((L : ℝ) ^ (1 - η / 2)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hS0 : 0 ≤ ∑ i ∈ Finset.range N, f i := Finset.sum_nonneg (fun i _ => by simp only [hf]; positivity)
  have ha0 : (0 : ℝ) ≤ a * 2 ^ e := by positivity
  rcases lt_or_ge L N with hL | hL
  · have : f L ≤ ∑ i ∈ Finset.range N, f i :=
      Finset.single_le_sum (fun i _ => by simp only [hf]; positivity) (Finset.mem_range.mpr hL)
    calc f L ≤ ∑ i ∈ Finset.range N, f i := this
      _ ≤ (∑ i ∈ Finset.range N, f i) * 2 ^ ((L : ℝ) ^ (1 - η / 2)) := le_mul_of_one_le_right hS0 hg1
      _ ≤ _ := by nlinarith
  · have hp := pointwise η hη1 C d a e L
    have hexpo := hN L hL
    have h2 : (2 : ℝ) ^ ((e * C : ℕ) * (L : ℝ) ^ (1 - η)
        + (e * (3 * d + 1) : ℕ) * Real.logb 2 ((L : ℝ) + 2)) ≤ 2 ^ ((L : ℝ) ^ (1 - η / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hexpo)
    calc f L ≤ _ := hp
      _ ≤ (a : ℝ) * 2 ^ e * 2 ^ ((L : ℝ) ^ (1 - η / 2)) := mul_le_mul_of_nonneg_left h2 ha0
      _ ≤ _ := by nlinarith

/-- **Stage A bridge.** Under the simulation hypothesis, the site's Weak ETH implies OpenAI's
`WeakETH` (openai/math family 379, `OAI.Computability.MultitapeWeakETH.WeakETH`). -/
theorem siteWeakETH_implies_openAI_WeakETH (hsim : SimulationHypothesis) :
    SiteWeakETH → WeakETH := by
  intro hsite hpsd
  obtain ⟨η, C, d, M, hη0, hη1, hM⟩ := hpsd
  obtain ⟨a, e, hae⟩ := hsim M
  obtain ⟨h, hh⟩ := hae (timeFn η C d) (timeFn_mono η hη1 C d) (by
    intro v F hF
    obtain ⟨t, ht, htb⟩ := hM v F hF
    refine ⟨t, ?_, ht⟩
    unfold timeFn
    exact_mod_cast htb.trans (Nat.le_ceil _))
  obtain ⟨K, hK⟩ := global_bound η hη0 hη1 C d a e
  exact hsite (η / 2) (by linarith) (by linarith) K ⟨h, fun L => (by exact_mod_cast hh L : (h.time L : ℝ) ≤ _).trans (hK L)⟩

end WeakETHBridge

#print axioms WeakETHBridge.siteWeakETH_implies_openAI_WeakETH

/-! # Stage B: simulating an OpenAI multitape machine on a Mathlib `FinTM2`. -/

namespace WeakETHBridge.Sim

open OAI.DepthThreeLowerBound Turing

variable (M : FiniteMultiTapeMachine)

/-- Stack indices: `inl 0` input (Bool), `inl 1` output (Bool),
`inr (false, k)` left part of tape `k`, `inr (true, k)` head-and-right part of tape `k`. -/
abbrev Stk := Fin 2 ⊕ (Bool × M.K)

/-- Stack alphabets. -/
@[reducible] def SΓ : Stk M → Type
  | .inl _ => Bool
  | .inr _ => M.Γ

instance (s : Stk M) : Fintype (SΓ M s) := by cases s <;> unfold SΓ <;> infer_instance
instance (p : Bool × M.K) : Inhabited (SΓ M (.inr p)) := inferInstanceAs (Inhabited M.Γ)

theorem default_eq (p : Bool × M.K) : (default : SΓ M (.inr p)) = (default : M.Γ) := rfl

abbrev inp : Stk M := .inl 0
abbrev out : Stk M := .inl 1
abbrev lft (k : M.K) : Stk M := .inr (false, k)
abbrev rgt (k : M.K) : Stk M := .inr (true, k)

/-- Program labels: `0` copy pass 1, `1` copy pass 2, `2` simulate, `3` clean up. -/
abbrev Lbl := Fin 4

/-- Internal state: simulated state, head buffer, scratch symbol, scratch bit,
emptiness flags, answer bit. -/
abbrev Var := M.Q × (M.K → M.Γ) × Option M.Γ × Option Bool × (Stk M → Bool) × Bool

def var0 : Var M := (M.initialState, fun _ => default, none, none, fun _ => false, false)

abbrev Stm := TM2.Stmt (SΓ M) Lbl (Var M)

open TM2.Stmt

variable {M}

/-- The result of one simulated multitape step, read from the internal state. -/
def act (v : Var M) := M.code v.1 v.2.1

def setGot (v : Var M) (o : Option M.Γ) : Var M := (v.1, v.2.1, o, v.2.2.2)
def setGotB (v : Var M) (o : Option Bool) : Var M := (v.1, v.2.1, v.2.2.1, o, v.2.2.2.2)
def setBuf (v : Var M) (k : M.K) (g : M.Γ) : Var M := (v.1, Function.update v.2.1 k g, v.2.2)
def setFlag (v : Var M) (s : Stk M) (b : Bool) : Var M :=
  (v.1, v.2.1, v.2.2.1, v.2.2.2.1, Function.update v.2.2.2.2.1 s b, v.2.2.2.2.2)
def setAns (v : Var M) (b : Bool) : Var M := (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, b)
def setQ (v : Var M) (q : M.Q) : Var M := (q, v.2)

/-- Written symbol and head move for tape `k`, from the pending action. -/
def wr (v : Var M) (k : M.K) : M.Γ := ((act v).map fun o => o.2.1 k).getD default
def mv (v : Var M) (k : M.K) : HeadMove := ((act v).map fun o => o.2.2 k).getD .stay
def nq (v : Var M) : M.Q := ((act v).map fun o => o.1).getD v.1

def isLeft : HeadMove → Bool | .left => true | _ => false
def isRight : HeadMove → Bool | .right => true | _ => false

/-- Read every head into the buffer. -/
def readAll : List M.K → Stm M → Stm M
  | [], s => s
  | k :: ks, s => peek (rgt M k) (fun v o => setBuf v k ((o : Option M.Γ).getD default)) (readAll ks s)

/-- Write and move on tape `k`. -/
def stepTape (k : M.K) (s : Stm M) : Stm M :=
  pop (rgt M k) (fun v _ => v) <|
  branch (fun v => isRight (mv v k))
    (push (lft M k) (fun v => wr v k) s)
    (push (rgt M k) (fun v => wr v k) <|
      branch (fun v => isLeft (mv v k))
        (pop (lft M k) setGot (push (rgt M k) (fun v => v.2.2.1.getD default) s))
        s)

def stepAll : List M.K → Stm M → Stm M
  | [], s => s
  | k :: ks, s => stepTape k (stepAll ks s)

/-- Record emptiness of every stack. -/
def flagAll : List (Stk M) → Stm M → Stm M
  | [], s => s
  | t :: ts, s => peek t (fun v o => setFlag v t o.isSome) (flagAll ts s)

/-- Pop from the first nonempty stack and loop; if all are empty, output the answer and halt. -/
def popFirst : List (Stk M) → Stm M
  | [] => push (out M) (fun v => v.2.2.2.2.2) (load (fun _ => var0 M) halt)
  | t :: ts => branch (fun v => v.2.2.2.2.1 t) (pop t (fun v _ => v) (goto fun _ => 3)) (popFirst ts)

variable (M)

noncomputable def tapes : List M.K := (Finset.univ : Finset M.K).toList
noncomputable def stks : List (Stk M) := (Finset.univ : Finset (Stk M)).toList

/-- The program. -/
noncomputable def prog : Lbl → Stm M
  | 0 => pop (inp M) setGotB <|
      branch (fun v => v.2.2.2.1.isSome)
        (push (lft M M.inputTape) (fun v => M.inputSymbol (v.2.2.2.1.getD false)) (goto fun _ => 0))
        (goto fun _ => 1)
  | 1 => pop (lft M M.inputTape) setGot <|
      branch (fun v => v.2.2.1.isSome)
        (push (rgt M M.inputTape) (fun v => v.2.2.1.getD default) (goto fun _ => 1))
        (goto fun _ => 2)
  | 2 => readAll (tapes M) <|
      branch (fun v => (act v).isSome)
        (stepAll (tapes M) (load (fun v => setQ v (nq v)) (goto fun _ => 2)))
        (load (fun v => setAns v (M.accept v.1)) (goto fun _ => 3))
  | 3 => flagAll (stks M) (popFirst (stks M))

/-- The simulating machine. -/
noncomputable def tm : FinTM2 where
  K := Stk M
  k₀ := inp M
  k₁ := out M
  Γ := SΓ M
  Λ := Lbl
  main := 0
  σ := Var M
  initialState := var0 M
  Γk₀Fin := by show Fintype Bool; infer_instance
  m := prog M

/-! ## Semantics of the building blocks -/

section Sem

variable {M}

abbrev Stks := ∀ s : Stk M, List (SΓ M s)

/-- The symbol under head `k`, read from stack `rgt k` (blank if empty). -/
def hd (S : Stks (M := M)) (k : M.K) : M.Γ := ((S (rgt M k)).head? : Option M.Γ).getD default

/-- The buffer after reading heads `ks`. -/
def readBuf (S : Stks (M := M)) : List M.K → Var M → Var M
  | [], v => v
  | k :: ks, v => readBuf S ks (setBuf v k (hd S k))

theorem stepAux_readAll (ks : List M.K) (s : Stm M) (v : Var M) (S : Stks (M := M)) :
    TM2.stepAux (readAll ks s) v S = TM2.stepAux s (readBuf S ks v) S := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp only [readAll, TM2.stepAux, readBuf]; exact ih _

theorem readBuf_fst (S : Stks (M := M)) (ks : List M.K) (v : Var M) : (readBuf S ks v).1 = v.1 := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp only [readBuf]; rw [ih]; rfl

theorem readBuf_rest (S : Stks (M := M)) (ks : List M.K) (v : Var M) :
    (readBuf S ks v).2.2 = v.2.2 := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp only [readBuf]; rw [ih]; rfl

theorem readBuf_buf (S : Stks (M := M)) (ks : List M.K) (v : Var M) (k : M.K) :
    (readBuf S ks v).2.1 k = if k ∈ ks then hd S k else v.2.1 k := by
  induction ks generalizing v with
  | nil => simp [readBuf]
  | cons j ks ih =>
    simp only [readBuf]; rw [ih]
    by_cases hk : k ∈ ks
    · simp [hk]
    · by_cases hj : k = j
      · subst hj; simp [hk, setBuf]
      · simp [hk, hj, setBuf, Function.update_of_ne hj]

/-- New left stack of tape `k` after writing and moving. -/
def newL (v : Var M) (S : Stks (M := M)) (k : M.K) : List M.Γ :=
  match mv v k with
  | .right => wr v k :: (S (lft M k) : List M.Γ)
  | .stay => S (lft M k)
  | .left => (S (lft M k) : List M.Γ).tail

/-- New right (head) stack of tape `k` after writing and moving. -/
def newR (v : Var M) (S : Stks (M := M)) (k : M.K) : List M.Γ :=
  match mv v k with
  | .right => (S (rgt M k) : List M.Γ).tail
  | .stay => wr v k :: (S (rgt M k) : List M.Γ).tail
  | .left => ((S (lft M k)).head? : Option M.Γ).getD default :: wr v k :: (S (rgt M k) : List M.Γ).tail

/-- Stacks after the step on tape `k`. -/
def tapeUpd (v : Var M) (k : M.K) (S : Stks (M := M)) : Stks (M := M) :=
  Function.update (Function.update S (lft M k) (newL v S k)) (rgt M k) (newR v S k)

theorem lft_ne_rgt (k j : M.K) : lft M k ≠ rgt M j := by simp

theorem stepAux_stepTape (k : M.K) (s : Stm M) (v : Var M) (S : Stks (M := M)) :
    ∃ v' : Var M, v'.1 = v.1 ∧ v'.2.1 = v.2.1 ∧
      TM2.stepAux (stepTape k s) v S = TM2.stepAux s v' (tapeUpd v k S) := by
  unfold stepTape tapeUpd newL newR
  have hne : rgt M k ≠ lft M k := (lft_ne_rgt k k).symm
  rcases hm : mv v k with _ | _ | _
  · -- left
    refine ⟨setGot v ((S (lft M k)).head?), rfl, rfl, ?_⟩
    simp only [TM2.stepAux, hm, isRight, isLeft, cond_false, cond_true, Function.update_self,
      Function.update_of_ne hne, Function.update_of_ne hne.symm, setGot]
    congr 1
    funext x
    by_cases h1 : x = rgt M k
    · subst h1; simp [Function.update] <;> rfl
    · by_cases h2 : x = lft M k
      · subst h2; simp [Function.update, h1] <;> rfl
      · simp [Function.update, h1, h2]
  · -- stay
    refine ⟨v, rfl, rfl, ?_⟩
    simp only [TM2.stepAux, hm, isRight, isLeft, cond_false, cond_true, Function.update_self,
      Function.update_idem, Function.update_eq_self]
  · -- right
    refine ⟨v, rfl, rfl, ?_⟩
    simp only [TM2.stepAux, hm, isRight, isLeft, cond_false, cond_true, Function.update_self,
      Function.update_of_ne hne, Function.update_of_ne hne.symm]
    congr 1
    funext x
    by_cases h1 : x = rgt M k
    · subst h1; simp [Function.update] <;> rfl
    · by_cases h2 : x = lft M k
      · subst h2; simp [Function.update, h1] <;> rfl
      · simp [Function.update, h1, h2]

theorem tapeUpd_congr {v w : Var M} (h1 : v.1 = w.1) (h2 : v.2.1 = w.2.1) :
    tapeUpd v = tapeUpd w := by
  funext k S
  simp only [tapeUpd, newL, newR, wr, mv, act, h1, h2]

theorem stepAux_stepAll (ks : List M.K) (s : Stm M) (v : Var M) (S : Stks (M := M)) :
    ∃ v' : Var M, v'.1 = v.1 ∧ v'.2.1 = v.2.1 ∧
      TM2.stepAux (stepAll ks s) v S = TM2.stepAux s v' (ks.foldl (fun S k => tapeUpd v k S) S) := by
  induction ks generalizing v S with
  | nil => exact ⟨v, rfl, rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨v1, h1, h2, e1⟩ := stepAux_stepTape k (stepAll ks s) v S
    obtain ⟨v2, h3, h4, e2⟩ := ih v1 (tapeUpd v k S)
    refine ⟨v2, h3.trans h1, h4.trans h2, ?_⟩
    simp only [stepAll, List.foldl_cons]
    rw [e1, e2, tapeUpd_congr h1 h2]

theorem tapeUpd_lft (v : Var M) (k : M.K) (S : Stks (M := M)) :
    tapeUpd v k S (lft M k) = newL v S k := by
  simp [tapeUpd, Function.update] <;> rfl

theorem tapeUpd_rgt (v : Var M) (k : M.K) (S : Stks (M := M)) :
    tapeUpd v k S (rgt M k) = newR v S k := by
  simp [tapeUpd, Function.update] <;> rfl

theorem tapeUpd_other (v : Var M) (k : M.K) (S : Stks (M := M)) (s : Stk M)
    (h1 : s ≠ lft M k) (h2 : s ≠ rgt M k) : tapeUpd v k S s = S s := by
  simp [tapeUpd, Function.update, h1, h2]

theorem newL_congr (v : Var M) (S T : Stks (M := M)) (k : M.K)
    (h1 : S (lft M k) = T (lft M k)) : newL v S k = newL v T k := by
  simp only [newL, h1]

theorem newR_congr (v : Var M) (S T : Stks (M := M)) (k : M.K)
    (h1 : S (lft M k) = T (lft M k)) (h2 : S (rgt M k) = T (rgt M k)) :
    newR v S k = newR v T k := by
  simp only [newR, h1, h2]

theorem foldl_tapeUpd (v : Var M) (ks : List M.K) (hks : ks.Nodup) (S : Stks (M := M)) :
    (∀ k ∈ ks, ks.foldl (fun S k => tapeUpd v k S) S (lft M k) = newL v S k ∧
      ks.foldl (fun S k => tapeUpd v k S) S (rgt M k) = newR v S k) ∧
    (∀ s, (∀ k ∈ ks, s ≠ lft M k ∧ s ≠ rgt M k) →
      ks.foldl (fun S k => tapeUpd v k S) S s = S s) := by
  induction ks generalizing S with
  | nil => exact ⟨by simp, fun _ _ => rfl⟩
  | cons k ks ih =>
    rw [List.nodup_cons] at hks
    obtain ⟨ihA, ihB⟩ := ih hks.2 (tapeUpd v k S)
    have hk : ∀ j ∈ ks, j ≠ k := fun j hj e => hks.1 (e ▸ hj)
    refine ⟨fun j hj => ?_, fun s hs => ?_⟩
    · simp only [List.foldl_cons]
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [ihB _ (fun i hi => ⟨(by intro e; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e; exact hk i hi e.symm), by simp⟩), ihB _ (fun i hi => ⟨by simp, (by intro e; simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e; exact hk i hi e.symm)⟩),
          tapeUpd_lft, tapeUpd_rgt]
        exact ⟨rfl, rfl⟩
      · obtain ⟨a, b⟩ := ihA j hj
        rw [a, b]
        have hjk := hk j hj
        have e1 : tapeUpd v k S (lft M j) = S (lft M j) := tapeUpd_other v k S _ (by simp [hjk]) (by simp)
        have e2 : tapeUpd v k S (rgt M j) = S (rgt M j) := tapeUpd_other v k S _ (by simp) (by simp [hjk])
        exact ⟨newL_congr v _ _ j e1, newR_congr v _ _ j e1 e2⟩
    · simp only [List.foldl_cons]
      rw [ihB s (fun i hi => hs i (List.mem_cons_of_mem _ hi))]
      obtain ⟨a, b⟩ := hs k (List.mem_cons_self ..)
      exact tapeUpd_other v k S s a b

/-! ## Tapes as pairs of stacks -/

/-- Tape `k` of `c` is represented by stacks `lft k` (reversed left part) and `rgt k`. -/
def Rep (c : M.Cfg) (S : Stks (M := M)) : Prop :=
  ∀ k, c.tapes k = Tape.mk₂ (S (lft M k) : List M.Γ) (S (rgt M k) : List M.Γ)

theorem headI_eq {α} [Inhabited α] (l : List α) : l.headI = l.head?.getD default := by
  cases l <;> rfl

theorem head_rep {c : M.Cfg} {S : Stks (M := M)} (h : Rep c S) (k : M.K) :
    (c.tapes k).head = hd S k := by
  rw [h k]; unfold hd
  generalize (S (rgt M k) : List M.Γ) = R
  simp only [Tape.mk₂, Tape.mk'_head, ListBlank.head_mk, headI_eq]

theorem tape_step {c : M.Cfg} {S : Stks (M := M)} (h : Rep c S) {v : Var M}
    {out : M.Q × (M.K → M.Γ) × (M.K → HeadMove)} (hout : act v = some out) (k : M.K) :
    (out.2.2 k).apply ((c.tapes k).write (out.2.1 k)) =
      Tape.mk₂ (newL v S k) (newR v S k) := by
  have hw : wr v k = out.2.1 k := by simp [wr, hout]
  have hm : mv v k = out.2.2 k := by simp [mv, hout]
  rw [h k, ← hw, ← hm]
  unfold newL newR
  generalize (S (lft M k) : List M.Γ) = L
  generalize (S (rgt M k) : List M.Γ) = R
  rcases mv v k with _ | _ | _ <;>
    simp [HeadMove.apply, Tape.mk₂, Tape.write_mk', Tape.move_left_mk', Tape.move_right_mk',
      ListBlank.tail_mk, ListBlank.cons_mk, ListBlank.head_mk, ListBlank.head_cons,
      ListBlank.tail_cons, headI_eq]

/-! ## One simulated step -/

abbrev TCfg := TM2.Cfg (SΓ M) Lbl (Var M)

theorem mem_tapes (k : M.K) : k ∈ tapes M := Finset.mem_toList.2 (Finset.mem_univ k)

theorem act_read {c : M.Cfg} {S : Stks (M := M)} (h : Rep c S) {v : Var M} (hq : v.1 = c.q) :
    act (readBuf S (tapes M) v) = M.code c.q (fun k => (c.tapes k).head) := by
  simp only [act, readBuf_fst, hq]
  congr 1; funext k
  rw [readBuf_buf, if_pos (mem_tapes k), head_rep h]

theorem step2_some {c c' : M.Cfg} {v : Var M} {S : Stks (M := M)} (h : Rep c S) (hq : v.1 = c.q)
    (hc : M.step c = some c') :
    ∃ v' S', TM2.step (prog M) (⟨some 2, v, S⟩ : TCfg (M := M)) = some ⟨some 2, v', S'⟩ ∧
      v'.1 = c'.q ∧ Rep c' S' ∧ ∀ i, S' (.inl i) = S (.inl i) := by
  have hact := act_read h hq
  obtain ⟨out, hout, rfl⟩ : ∃ out, M.code c.q (fun k => (c.tapes k).head) = some out ∧
      c' = multiTapeUpdate c out.1 out.2.1 out.2.2 := by
    simp only [FiniteMultiTapeMachine.step, multiTapeStep] at hc
    rcases e : M.code c.q (fun k => (c.tapes k).head) with _ | out
    · simp [e] at hc
    · simp only [e, Option.map_some, Option.some.injEq] at hc
      exact ⟨out, rfl, hc.symm⟩
  set v1 := readBuf S (tapes M) v with hv1
  have hact' : act v1 = some out := hact.trans hout
  obtain ⟨v2, h1, h2, e⟩ :=
    stepAux_stepAll (tapes M) (load (fun v => setQ v (nq v)) (goto fun _ => 2)) v1 S
  have hF := foldl_tapeUpd v1 (tapes M) (Finset.nodup_toList _) S
  refine ⟨setQ v2 (nq v2), (tapes M).foldl (fun S k => tapeUpd v1 k S) S, ?_, ?_, ?_, ?_⟩
  · simp only [TM2.step, prog, stepAux_readAll, ← hv1, TM2.stepAux, hact', Option.isSome_some,
      cond_true]
    rw [e]; rfl
  · have : act v2 = act v1 := by simp only [act, h1, h2]
    simp [setQ, nq, this, hact', multiTapeUpdate]
  · intro k
    obtain ⟨A, B⟩ := hF.1 k (mem_tapes k)
    show (out.2.2 k).apply ((c.tapes k).write (out.2.1 k)) = _
    rw [tape_step h hact' k, A, B]
  · intro i
    exact hF.2 _ (fun k _ => ⟨by simp, by simp⟩)

theorem step2_none {c : M.Cfg} {v : Var M} {S : Stks (M := M)} (h : Rep c S) (hq : v.1 = c.q)
    (hc : M.step c = none) :
    ∃ v', TM2.step (prog M) (⟨some 2, v, S⟩ : TCfg (M := M)) = some ⟨some 3, v', S⟩ ∧
      v'.2.2.2.2.2 = M.accept c.q := by
  have hact := act_read h hq
  have hnone : M.code c.q (fun k => (c.tapes k).head) = none := by
    simp only [FiniteMultiTapeMachine.step, multiTapeStep] at hc
    rcases e : M.code c.q (fun k => (c.tapes k).head) with _ | out
    · rfl
    · simp [e] at hc
  refine ⟨setAns (readBuf S (tapes M) v) (M.accept (readBuf S (tapes M) v).1), ?_, ?_⟩
  · simp only [TM2.step, prog, stepAux_readAll, TM2.stepAux, hact, hnone, Option.isSome_none,
      cond_false]
  · simp [setAns, readBuf_fst, hq]

/-! ## Multi-step runs -/

/-- `run n a = some b`: `b` is reached from `a` in exactly `n` steps. -/
noncomputable def run (n : ℕ) (a : TCfg (M := M)) : Option (TCfg (M := M)) :=
  (flip bind (TM2.step (prog M)))^[n] (some a)

theorem run_succ (n : ℕ) (a b : TCfg (M := M)) (h : TM2.step (prog M) a = some b) :
    run (n + 1) a = run n b := by
  simp only [run, Function.iterate_succ_apply, flip]; exact congrArg _ h

theorem run_add (m n : ℕ) (a b : TCfg (M := M)) (h : run m a = some b) :
    run (n + m) a = run n b := by
  simp only [run, Function.iterate_add_apply] at h ⊢; rw [h]

theorem run_zero (a : TCfg (M := M)) : run 0 a = some a := rfl

/-! ### Phase 0: move the input onto `lft inputTape` (reversed). -/

theorem step0_nil (v : Var M) (S : Stks (M := M)) (hS : S (inp M) = []) :
    TM2.step (prog M) (⟨some 0, v, S⟩ : TCfg (M := M)) = some ⟨some 1, setGotB v none, S⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_nil, List.tail_nil]
  simp [setGotB, Function.update_eq_self_iff, hS]

theorem step0_cons (v : Var M) (S : Stks (M := M)) (b : Bool) (l : List Bool)
    (hS : S (inp M) = b :: l) :
    TM2.step (prog M) (⟨some 0, v, S⟩ : TCfg (M := M)) = some ⟨some 0, setGotB v (some b),
      Function.update (Function.update S (inp M) l) (lft M M.inputTape)
        (M.inputSymbol b :: (S (lft M M.inputTape) : List M.Γ))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_cons, List.tail_cons]
  simp [setGotB, Function.update]

theorem phase0 (l : List Bool) (v : Var M) (S : Stks (M := M)) (hS : S (inp M) = l) :
    ∃ v' S', run (l.length + 1) (⟨some 0, v, S⟩ : TCfg (M := M)) = some ⟨some 1, v', S'⟩ ∧
      v'.1 = v.1 ∧ S' (inp M) = [] ∧
      (S' (lft M M.inputTape) : List M.Γ) =
        (l.map M.inputSymbol).reverse ++ (S (lft M M.inputTape) : List M.Γ) ∧
      ∀ s, s ≠ inp M → s ≠ lft M M.inputTape → S' s = S s := by
  induction l generalizing v S with
  | nil =>
    refine ⟨setGotB v none, S, ?_, rfl, hS, by simp, fun _ _ _ => rfl⟩
    rw [List.length_nil, run_succ 0 _ _ (step0_nil v S hS)]; rfl
  | cons b l ih =>
    have hne : inp M ≠ lft M M.inputTape := by simp
    obtain ⟨v', S', hr, hv, ha, hb, hc⟩ := ih (setGotB v (some b))
      (Function.update (Function.update S (inp M) l) (lft M M.inputTape)
        (M.inputSymbol b :: (S (lft M M.inputTape) : List M.Γ)))
      (by simp [Function.update, hne.symm])
    refine ⟨v', S', ?_, hv, ha, ?_, fun s h1 h2 => ?_⟩
    · rw [List.length_cons, run_succ _ _ _ (step0_cons v S b l hS), hr]
    · rw [hb]; simp [Function.update]
    · rw [hc s h1 h2]; simp [Function.update, h1, h2]

/-! ### Phase 1: move `lft inputTape` onto `rgt inputTape`. -/

theorem step1_nil (v : Var M) (S : Stks (M := M)) (hS : S (lft M M.inputTape) = []) :
    TM2.step (prog M) (⟨some 1, v, S⟩ : TCfg (M := M)) = some ⟨some 2, setGot v none, S⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_nil, List.tail_nil]
  simp [setGot, Function.update_eq_self_iff, hS]

theorem step1_cons (v : Var M) (S : Stks (M := M)) (a : M.Γ) (l : List M.Γ)
    (hS : (S (lft M M.inputTape) : List M.Γ) = a :: l) :
    TM2.step (prog M) (⟨some 1, v, S⟩ : TCfg (M := M)) = some ⟨some 1, setGot v (some a),
      Function.update (Function.update S (lft M M.inputTape) l) (rgt M M.inputTape)
        (a :: (S (rgt M M.inputTape) : List M.Γ))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_cons, List.tail_cons]
  simp [setGot, Function.update]

theorem phase1 (l : List M.Γ) (v : Var M) (S : Stks (M := M))
    (hS : (S (lft M M.inputTape) : List M.Γ) = l) :
    ∃ v' S', run (l.length + 1) (⟨some 1, v, S⟩ : TCfg (M := M)) = some ⟨some 2, v', S'⟩ ∧
      v'.1 = v.1 ∧ S' (lft M M.inputTape) = [] ∧
      (S' (rgt M M.inputTape) : List M.Γ) = l.reverse ++ (S (rgt M M.inputTape) : List M.Γ) ∧
      ∀ s, s ≠ lft M M.inputTape → s ≠ rgt M M.inputTape → S' s = S s := by
  induction l generalizing v S with
  | nil =>
    refine ⟨setGot v none, S, ?_, rfl, hS, by simp, fun _ _ _ => rfl⟩
    rw [List.length_nil, run_succ 0 _ _ (step1_nil v S hS)]; rfl
  | cons a l ih =>
    have hne : lft M M.inputTape ≠ rgt M M.inputTape := by simp
    obtain ⟨v', S', hr, hv, ha, hb, hc⟩ := ih (setGot v (some a))
      (Function.update (Function.update S (lft M M.inputTape) l) (rgt M M.inputTape)
        (a :: (S (rgt M M.inputTape) : List M.Γ)))
      (by simp [Function.update, hne])
    refine ⟨v', S', ?_, hv, ha, ?_, fun s h1 h2 => ?_⟩
    · rw [List.length_cons, run_succ _ _ _ (step1_cons v S a l hS), hr]
    · rw [hb]; simp [Function.update]
    · rw [hc s h1 h2]; simp [Function.update, h1, h2]

/-! ### Phase 2: the simulation loop -/

/-- Total length of the tape stacks. -/
def tsz (S : Stks (M := M)) : ℕ :=
  ∑ k : M.K, ((S (lft M k) : List M.Γ).length + (S (rgt M k) : List M.Γ).length)

theorem newLR_len (v : Var M) (S : Stks (M := M)) (k : M.K) :
    (newL v S k).length + (newR v S k).length ≤
      (S (lft M k) : List M.Γ).length + (S (rgt M k) : List M.Γ).length + 2 := by
  unfold newL newR
  generalize (S (lft M k) : List M.Γ) = L
  generalize (S (rgt M k) : List M.Γ) = R
  rcases mv v k with _ | _ | _
  all_goals (dsimp only; simp only [List.length_cons, List.length_tail]; omega)

theorem step2_some' {c c' : M.Cfg} {v : Var M} {S : Stks (M := M)} (h : Rep c S) (hq : v.1 = c.q)
    (hc : M.step c = some c') :
    ∃ v' S', TM2.step (prog M) (⟨some 2, v, S⟩ : TCfg (M := M)) = some ⟨some 2, v', S'⟩ ∧
      v'.1 = c'.q ∧ Rep c' S' ∧ (∀ i, S' (.inl i) = S (.inl i)) ∧
      tsz S' ≤ tsz S + 2 * Fintype.card M.K := by
  have hact := act_read h hq
  obtain ⟨out, hout, rfl⟩ : ∃ out, M.code c.q (fun k => (c.tapes k).head) = some out ∧
      c' = multiTapeUpdate c out.1 out.2.1 out.2.2 := by
    simp only [FiniteMultiTapeMachine.step, multiTapeStep] at hc
    rcases e : M.code c.q (fun k => (c.tapes k).head) with _ | out
    · simp [e] at hc
    · simp only [e, Option.map_some, Option.some.injEq] at hc
      exact ⟨out, rfl, hc.symm⟩
  set v1 := readBuf S (tapes M) v with hv1
  have hact' : act v1 = some out := hact.trans hout
  obtain ⟨v2, h1, h2, e⟩ :=
    stepAux_stepAll (tapes M) (load (fun v => setQ v (nq v)) (goto fun _ => 2)) v1 S
  have hF := foldl_tapeUpd v1 (tapes M) (Finset.nodup_toList _) S
  refine ⟨setQ v2 (nq v2), (tapes M).foldl (fun S k => tapeUpd v1 k S) S, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [TM2.step, prog, stepAux_readAll, ← hv1, TM2.stepAux, hact', Option.isSome_some,
      cond_true]
    rw [e]; rfl
  · have : act v2 = act v1 := by simp only [act, h1, h2]
    simp [setQ, nq, this, hact', multiTapeUpdate]
  · intro k
    obtain ⟨A, B⟩ := hF.1 k (mem_tapes k)
    show (out.2.2 k).apply ((c.tapes k).write (out.2.1 k)) = _
    rw [tape_step h hact' k, A, B]
  · intro i
    exact hF.2 _ (fun k _ => ⟨by simp, by simp⟩)
  · unfold tsz
    have hle : ∀ k ∈ (Finset.univ : Finset M.K),
        ((tapes M).foldl (fun S k => tapeUpd v1 k S) S (lft M k) : List M.Γ).length +
          ((tapes M).foldl (fun S k => tapeUpd v1 k S) S (rgt M k) : List M.Γ).length ≤
        ((S (lft M k) : List M.Γ).length + (S (rgt M k) : List M.Γ).length) + 2 := by
      intro k _
      obtain ⟨A, B⟩ := hF.1 k (mem_tapes k)
      rw [A, B]
      exact newLR_len v1 S k
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega

theorem runSteps_none (n : ℕ) : runSteps M.step n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runSteps, Function.iterate_succ_apply'] at ih ⊢; rw [ih]; rfl

theorem runSteps_succ (n : ℕ) (c : M.Cfg) :
    runSteps M.step (n + 1) (some c) = runSteps M.step n (M.step c) := by
  simp only [runSteps, Function.iterate_succ_apply]; rfl

theorem sim_loop (k : ℕ) : ∀ (c c' : M.Cfg) (v : Var M) (S : Stks (M := M)), Rep c S → v.1 = c.q →
    runSteps M.step k (some c) = some c' → M.step c' = none →
    ∃ v' S', run (k + 1) (⟨some 2, v, S⟩ : TCfg (M := M)) = some ⟨some 3, v', S'⟩ ∧
      v'.2.2.2.2.2 = M.accept c'.q ∧ (∀ i, S' (.inl i) = S (.inl i)) ∧
      tsz S' ≤ tsz S + k * (2 * Fintype.card M.K) := by
  induction k with
  | zero =>
    intro c c' v S h hq hr hn
    obtain rfl : c = c' := Option.some.inj hr
    obtain ⟨v', e, ha⟩ := step2_none h hq hn
    exact ⟨v', S, by rw [run_succ 0 _ _ e]; rfl, ha, fun _ => rfl, by simp⟩
  | succ k ih =>
    intro c c' v S h hq hr hn
    rw [runSteps_succ] at hr
    rcases hs : M.step c with _ | c1
    · rw [hs, runSteps_none] at hr; cases hr
    rw [hs] at hr
    obtain ⟨v1, S1, e, hq1, h1, hi1, hz1⟩ := step2_some' h hq hs
    obtain ⟨v', S', hr', ha, hi, hz⟩ := ih c1 c' v1 S1 h1 hq1 hr hn
    refine ⟨v', S', ?_, ha, fun i => (hi i).trans (hi1 i), ?_⟩
    · rw [run_succ _ _ _ e, hr']
    · calc tsz S' ≤ tsz S1 + k * (2 * Fintype.card M.K) := hz
        _ ≤ tsz S + 2 * Fintype.card M.K + k * (2 * Fintype.card M.K) := by omega
        _ = tsz S + (k + 1) * (2 * Fintype.card M.K) := by ring

/-! ### Phase 3: clear every stack, then output the answer -/

/-- Total length of all stacks. -/
def sz (S : Stks (M := M)) : ℕ := ∑ s : Stk M, (S s).length

abbrev flags (v : Var M) := v.2.2.2.2.1
abbrev ans (v : Var M) := v.2.2.2.2.2

theorem stepAux_flagAll (ts : List (Stk M)) (s : Stm M) (v : Var M) (S : Stks (M := M)) :
    ∃ v' : Var M, ans v' = ans v ∧ (∀ t ∈ ts, flags v' t = (S t).head?.isSome) ∧
      (∀ t, t ∉ ts → flags v' t = flags v t) ∧
      TM2.stepAux (flagAll ts s) v S = TM2.stepAux s v' S := by
  induction ts generalizing v with
  | nil => exact ⟨v, rfl, by simp, fun _ _ => rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨v', ha, hf, hu, e⟩ := ih (setFlag v t (S t).head?.isSome)
    refine ⟨v', ha, fun j hj => ?_, fun j hj => ?_, e⟩
    · by_cases hj' : j ∈ ts
      · exact hf j hj'
      · have : j = t := by simpa [hj'] using hj
        subst this
        rw [hu j hj']; simp [flags, setFlag]
    · rw [List.mem_cons, not_or] at hj
      rw [hu j hj.2]; simp [flags, setFlag, Function.update_of_ne hj.1]

theorem popFirst_none (ts : List (Stk M)) (v : Var M) (S : Stks (M := M))
    (h : ∀ t ∈ ts, flags v t = false) :
    TM2.stepAux (popFirst ts) v S =
      ⟨none, var0 M, Function.update S (out M) (ans v :: S (out M))⟩ := by
  induction ts with
  | nil => simp [popFirst, TM2.stepAux, ans]
  | cons t ts ih =>
    simp only [popFirst, TM2.stepAux, h t (List.mem_cons_self ..), cond_false]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem popFirst_some (ts : List (Stk M)) (v : Var M) (S : Stks (M := M))
    (hf : ∀ t ∈ ts, flags v t = (S t).head?.isSome) (hn : ∃ t ∈ ts, S t ≠ []) :
    ∃ t, S t ≠ [] ∧ TM2.stepAux (popFirst ts) v S = ⟨some 3, v, Function.update S t (S t).tail⟩ := by
  induction ts with
  | nil => simp at hn
  | cons t ts ih =>
    by_cases ht : S t = []
    · have hft : flags v t = false := by rw [hf t (List.mem_cons_self ..), ht]; rfl
      simp only [popFirst, TM2.stepAux, hft, cond_false]
      apply ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
      obtain ⟨j, hj, hjn⟩ := hn
      rcases List.mem_cons.1 hj with rfl | hj
      · exact absurd ht hjn
      · exact ⟨j, hj, hjn⟩
    · have hft : flags v t = true := by
        rw [hf t (List.mem_cons_self ..)]
        cases h : S t with
        | nil => exact absurd h ht
        | cons _ _ => rfl
      refine ⟨t, ht, ?_⟩
      simp only [popFirst, TM2.stepAux, hft, cond_true]

theorem sz_update (S : Stks (M := M)) (t : Stk M) (x : List (SΓ M t)) :
    sz (Function.update S t x) + (S t).length = sz S + x.length := by
  unfold sz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  rw [Finset.sum_congr rfl (fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])]
  simp only [Function.update_self]
  omega

theorem mem_stks (t : Stk M) : t ∈ stks M := Finset.mem_toList.2 (Finset.mem_univ t)

/-- The final configuration: all stacks empty except `out = [b]`. -/
def finalStk (b : Bool) : Stks (M := M) := Function.update (fun _ => []) (out M) [b]

theorem clean (n : ℕ) : ∀ (v : Var M) (S : Stks (M := M)), sz S = n → S (out M) = [] →
    run (n + 1) (⟨some 3, v, S⟩ : TCfg (M := M)) = some ⟨none, var0 M, finalStk (ans v)⟩ := by
  induction n with
  | zero =>
    intro v S hs ho
    have hS : S = fun _ => [] := by
      funext s
      have := (Finset.sum_eq_zero_iff.1 hs) s (Finset.mem_univ s)
      exact List.eq_nil_of_length_eq_zero this
    subst hS
    obtain ⟨v', ha, hf, -, e⟩ := stepAux_flagAll (stks M) (popFirst (stks M)) v (fun _ => [])
    have e2 := popFirst_none (stks M) v' (fun _ => []) (fun t ht => by rw [hf t ht]; rfl)
    have : TM2.step (prog M) (⟨some 3, v, fun _ => []⟩ : TCfg (M := M)) =
        some ⟨none, var0 M, finalStk (ans v)⟩ := by
      simp only [TM2.step, prog]; rw [e, e2, ha]; rfl
    rw [run_succ 0 _ _ this]; rfl
  | succ n ih =>
    intro v S hs ho
    obtain ⟨v', ha, hf, -, e⟩ := stepAux_flagAll (stks M) (popFirst (stks M)) v S
    have hn : ∃ t ∈ stks M, S t ≠ [] := by
      by_contra hc
      push_neg at hc
      have : sz S = 0 := Finset.sum_eq_zero (fun s _ => by rw [hc s (mem_stks s)]; rfl)
      omega
    obtain ⟨t, ht, e2⟩ := popFirst_some (stks M) v' S hf hn
    have hto : t ≠ out M := fun h => ht (h ▸ ho)
    have hstep : TM2.step (prog M) (⟨some 3, v, S⟩ : TCfg (M := M)) =
        some ⟨some 3, v', Function.update S t (S t).tail⟩ := by
      simp only [TM2.step, prog]; rw [e, e2]
    rw [run_succ _ _ _ hstep, ← ha]
    apply ih
    · have h1 := sz_update S t (S t).tail
      have h2 : 0 < (S t).length := List.length_pos_iff.2 ht
      simp only [List.length_tail] at h1
      omega
    · rw [Function.update_of_ne hto.symm]; exact ho

theorem sz_eq (S : Stks (M := M)) :
    sz S = (S (inp M)).length + (S (out M)).length + tsz S := by
  unfold sz tsz
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  simp only [inp, out, lft, rgt]
  omega

end Sem

/-! ## Stage B theorem -/

section Main

theorem initList_eq (input : List Bool) :
    ∃ S0 : Stks (M := M), (initList (tm M) input : TCfg (M := M)) =
        (⟨some (0 : Lbl), var0 M, S0⟩ : TCfg (M := M)) ∧
      S0 (inp M) = input ∧ ∀ s, s ≠ inp M → S0 s = [] := by
  refine ⟨(initList (tm M) input).stk, rfl, ?_, fun s hs => ?_⟩
  · simp [initList, tm]; rfl
  · simp [initList, tm, hs]

theorem haltList_eq (b : Bool) :
    (haltList (tm M) [b] : TCfg (M := M)) = (⟨none, var0 M, finalStk b⟩ : TCfg (M := M)) := by
  simp only [haltList, tm]
  congr 1
  funext s
  by_cases hs : s = out M
  · subst hs; simp [finalStk]; rfl
  · simp [finalStk, hs, Function.update_of_ne hs]

theorem simulate (input : List Bool) (b : Bool) (t : ℕ) (h : MultiTapeHaltsIn M input b t) :
    Nonempty (TM2OutputsInTime (tm M) input (some [b])
      ((2 * Fintype.card M.K + 4) * (t + input.length + 1))) := by
  obtain ⟨k, hk, c, hr, hn, hb⟩ := h
  obtain ⟨S0, e0, h0i, h0o⟩ := initList_eq M input
  -- phase 0
  obtain ⟨v1, S1, r1, hv1, h1i, h1l, h1o⟩ := phase0 input (var0 M) S0 h0i
  have hl1 : (S1 (lft M M.inputTape) : List M.Γ) = (input.map M.inputSymbol).reverse := by
    rw [h1l, h0o _ (by simp)]; simp
  -- phase 1
  obtain ⟨v2, S2, r2, hv2, h2l, h2r, h2o⟩ := phase1 _ v1 S1 hl1
  rw [List.length_reverse, List.length_map] at r2
  have hS2 : ∀ s, s ≠ lft M M.inputTape → s ≠ rgt M M.inputTape → s ≠ inp M → S2 s = [] := by
    intro s a1 a2 a3; rw [h2o s a1 a2, h1o s a3 a1, h0o s a3]
  have h2r' : (S2 (rgt M M.inputTape) : List M.Γ) = input.map M.inputSymbol := by
    rw [h2r, h1o _ (by simp) (by simp), h0o _ (by simp)]; simp
  have hrep : Rep (M.init input) S2 := by
    intro j
    by_cases hj : j = M.inputTape
    · subst hj
      simp only [FiniteMultiTapeMachine.init, if_pos rfl, Tape.mk₁]
      rw [h2l, h2r']; rfl
    · simp only [FiniteMultiTapeMachine.init, if_neg hj, Tape.mk₁]
      rw [hS2 _ (by simp [hj]) (by simp) (by simp), hS2 _ (by simp) (by simp [hj]) (by simp)]
  -- phase 2
  obtain ⟨v3, S3, r3, ha3, hi3, hz3⟩ :=
    sim_loop k (M.init input) c v2 S2 hrep (by rw [hv2, hv1]; rfl) hr hn
  have hS3i : S3 (inp M) = [] := by rw [hi3 0, h2o _ (by simp) (by simp), h1i]
  have hS3o : S3 (out M) = [] := by rw [hi3 1, hS2 _ (by simp) (by simp) (by simp)]
  have htsz2 : tsz S2 = input.length := by
    unfold tsz
    rw [Finset.sum_eq_single M.inputTape]
    · rw [h2l, h2r']; simp
    · intro j _ hj
      rw [hS2 _ (by simp [hj]) (by simp) (by simp), hS2 _ (by simp) (by simp [hj]) (by simp)]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  -- phase 3
  have r4 := clean (sz S3) v3 S3 rfl hS3o
  have hsz3 : sz S3 ≤ input.length + k * (2 * Fintype.card M.K) := by
    rw [sz_eq, hS3i, hS3o, ← htsz2]; simp only [List.length_nil, zero_add]; exact hz3
  -- compose
  have r12 := run_add _ (input.length + 1) _ _ r1
  rw [r2] at r12
  have r123 := run_add _ (k + 1) _ _ r12
  rw [r3] at r123
  have r1234 := run_add _ (sz S3 + 1) _ _ r123
  rw [r4] at r1234
  have hrun : run (sz S3 + 1 + (k + 1 + (input.length + 1 + (input.length + 1))))
      (initList (tm M) input : TCfg (M := M)) = some (haltList (tm M) [b]) := by
    rw [haltList_eq, e0, r1234, ← hb, ← ha3]; rfl
  have hle : sz S3 + 1 + (k + 1 + (input.length + 1 + (input.length + 1))) ≤
      (2 * Fintype.card M.K + 4) * (t + input.length + 1) := by
    have := Nat.mul_le_mul_right (2 * Fintype.card M.K) hk
    nlinarith
  exact ⟨⟨⟨_, hrun⟩, hle⟩⟩

end Main

end WeakETHBridge.Sim

/-! ## Discharging the simulation half of `SimulationHypothesis` -/

namespace WeakETHBridge

open OMA.S_weak_exponential_time_hypothesis OAI.DepthThreeLowerBound
open OAI.Algorithms.SubexponentialSAT OAI.Computability.MultitapeWeakETH
open Computability Turing

/-- **Encoding hypothesis** (what remains after Stage B). If the TM2 simulator `Sim.tm M` of a
multitape machine `M` outputs the right answer on every OpenAI-encoded width-≤3 CNF within
`T v ℓ` steps (`T` monotone), then some `TM2` machine decides the site's 3-SAT language within
`a · (T L (L+1)^3 + L + 1)^e` steps. Behind this: renaming a site formula to its occurring
variables, a polynomial-time re-encoding into OpenAI's format, and composing it with
`Sim.tm M`, all within Mathlib's `TM2`. -/
def EncodingHypothesis : Prop :=
  ∀ M : FiniteMultiTapeMachine, ∃ a e : ℕ, ∀ T : ℕ → ℕ → ℕ,
    (∀ v v' ℓ ℓ', v ≤ v' → ℓ ≤ ℓ' → T v ℓ ≤ T v' ℓ') →
    (∀ v (F : SAT.CNF (Fin v)), SAT.WidthAtMost 3 F →
      Nonempty (TM2OutputsInTime (Sim.tm M) (Encoding.encodeCNF F) (some [satAnswer v F])
        (T v (Encoding.encodeCNF F).length))) →
    ∃ h : TM2ComputableInTime id encodeBool threeSATDec,
      ∀ L, h.time L ≤ a * (T L ((L + 1) ^ 3) + L + 1) ^ e

/-- Stage B: the multitape-to-`TM2` simulation is proved, so the encoding hypothesis implies
the simulation hypothesis of Stage A. -/
theorem simulationHypothesis_of_encoding (henc : EncodingHypothesis) : SimulationHypothesis := by
  intro M
  obtain ⟨a, e, hae⟩ := henc M
  set c := 2 * Fintype.card M.K + 4 with hc
  refine ⟨a * (2 * c + 1) ^ e, 3 * e, fun T hT hM => ?_⟩
  obtain ⟨h, hh⟩ := hae (fun v ℓ => c * (T v ℓ + ℓ + 1))
    (fun v v' ℓ ℓ' hv hℓ => Nat.mul_le_mul_left _ (by have := hT v v' ℓ ℓ' hv hℓ; omega))
    (by
      intro v F hF
      obtain ⟨t, ht, hrun⟩ := hM v F hF
      obtain ⟨o⟩ := Sim.simulate M _ _ t hrun
      refine ⟨⟨o.toEvalsTo, o.steps_le_m.trans ?_⟩⟩
      exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨h, fun L => (hh L).trans ?_⟩
  set X := T L ((L + 1) ^ 3) + L + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hX3 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
  have hL3 : (L + 1) ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have key : c * (T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1) + L + 1 ≤ (2 * c + 1) * X ^ 3 := by
    have h1 : T L ((L + 1) ^ 3) + 1 ≤ X ^ 3 := by omega
    have h2 : L + 1 ≤ X ^ 3 := by omega
    nlinarith
  calc a * (c * (T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1) + L + 1) ^ e
      ≤ a * ((2 * c + 1) * X ^ 3) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left key e)
    _ = a * (2 * c + 1) ^ e * X ^ (3 * e) := by rw [mul_pow, ← pow_mul]; ring

/-- The bridge with the simulation proved: only the encoding hypothesis remains. -/
theorem siteWeakETH_implies_openAI_WeakETH' (henc : EncodingHypothesis) :
    SiteWeakETH → WeakETH :=
  siteWeakETH_implies_openAI_WeakETH (simulationHypothesis_of_encoding henc)

end WeakETHBridge

#print axioms WeakETHBridge.Sim.simulate
#print axioms WeakETHBridge.siteWeakETH_implies_openAI_WeakETH'

/-! # Stage C1: composing two Mathlib `FinTM2` machines (time bounds add). -/

set_option linter.unusedSectionVars false

namespace WeakETHBridge.Compose

open Turing Computability

variable (A B : FinTM2) (f : A.Γ A.k₁ → B.Γ B.k₀) [Inhabited (B.Γ B.k₀)]

/-- Stacks: `A`'s, `B`'s, and one temporary stack. -/
abbrev CK := A.K ⊕ B.K ⊕ Unit

@[reducible] def CΓ : CK A B → Type
  | .inl a => A.Γ a
  | .inr (.inl b) => B.Γ b
  | .inr (.inr _) => B.Γ B.k₀

/-- Labels: `A`'s, `B`'s, and two transfer labels. -/
abbrev CΛ := A.Λ ⊕ B.Λ ⊕ Fin 2

abbrev Cσ := A.σ × B.σ × Option (B.Γ B.k₀)

abbrev tmp : CK A B := .inr (.inr ())

abbrev CStmt := TM2.Stmt (CΓ A B) (CΛ A B) (Cσ A B)

/-- `A`'s program inside the composite; `halt` becomes a jump to the transfer. -/
def liftA : TM2.Stmt A.Γ A.Λ A.σ → CStmt A B
  | .push k g q => .push (.inl k) (fun w => g w.1) (liftA q)
  | .peek k g q => .peek (.inl k) (fun w o => (g w.1 o, w.2)) (liftA q)
  | .pop k g q => .pop (.inl k) (fun w o => (g w.1 o, w.2)) (liftA q)
  | .load g q => .load (fun w => (g w.1, w.2)) (liftA q)
  | .branch p q₁ q₂ => .branch (fun w => p w.1) (liftA q₁) (liftA q₂)
  | .goto l => .goto (fun w => .inl (l w.1))
  | .halt => .goto (fun _ => .inr (.inr 0))

/-- `B`'s program inside the composite. -/
def liftB : TM2.Stmt B.Γ B.Λ B.σ → CStmt A B
  | .push k g q => .push (.inr (.inl k)) (fun w => g w.2.1) (liftB q)
  | .peek k g q => .peek (.inr (.inl k)) (fun w o => (w.1, g w.2.1 o, w.2.2)) (liftB q)
  | .pop k g q => .pop (.inr (.inl k)) (fun w o => (w.1, g w.2.1 o, w.2.2)) (liftB q)
  | .load g q => .load (fun w => (w.1, g w.2.1, w.2.2)) (liftB q)
  | .branch p q₁ q₂ => .branch (fun w => p w.2.1) (liftB q₁) (liftB q₂)
  | .goto l => .goto (fun w => .inr (.inl (l w.2.1)))
  | .halt => .halt

/-- The transfer: label 0 moves `A`'s output (mapped by `f`) onto the temporary stack,
label 1 moves it onto `B`'s input stack, restoring the order, then `B` starts. -/
def prog : CΛ A B → CStmt A B
  | .inl l => liftA A B (A.m l)
  | .inr (.inl l) => liftB A B (B.m l)
  | .inr (.inr 0) =>
    .pop (.inl A.k₁) (fun w o => (w.1, w.2.1, o.map f)) <|
      .branch (fun w => w.2.2.isSome)
        (.push (tmp A B) (fun w => w.2.2.getD default) (.goto fun _ => .inr (.inr 0)))
        (.goto fun _ => .inr (.inr 1))
  | .inr (.inr 1) =>
    .pop (tmp A B) (fun w o => (w.1, w.2.1, o)) <|
      .branch (fun w => w.2.2.isSome)
        (.push (.inr (.inl B.k₀)) (fun w => w.2.2.getD default) (.goto fun _ => .inr (.inr 1)))
        (.goto fun _ => .inr (.inl B.main))

/-- The composite machine. -/
def tm : FinTM2 :=
  haveI := A.kFin; haveI := B.kFin; haveI := A.ΛFin; haveI := B.ΛFin; haveI := A.σFin; haveI := B.σFin; haveI := B.Γk₀Fin
  { K := CK A B
    k₀ := .inl A.k₀
    k₁ := .inr (.inl B.k₁)
    Γ := CΓ A B
    Λ := CΛ A B
    main := .inl A.main
    σ := Cσ A B
    initialState := (A.initialState, B.initialState, none)
    Γk₀Fin := A.Γk₀Fin
    m := prog A B f }

/-! ## Lifting `A` -/

abbrev CStk := ∀ k : CK A B, List (CΓ A B k)
abbrev CCfg := TM2.Cfg (CΓ A B) (CΛ A B) (Cσ A B)

variable {A B}

/-- `A`'s stacks inside the composite. -/
def rA (S : CStk A B) : ∀ a : A.K, List (A.Γ a) := fun a => S (.inl a)

/-- Replace `A`'s stacks. -/
def mA (S : CStk A B) (SA : ∀ a : A.K, List (A.Γ a)) : CStk A B
  | .inl a => SA a
  | .inr x => S (.inr x)

def lA : Option A.Λ → Option (CΛ A B)
  | none => some (.inr (.inr 0))
  | some l => some (.inl l)

theorem rA_update (S : CStk A B) (k : A.K) (x : List (A.Γ k)) :
    rA (Function.update S (.inl k) x) = Function.update (rA S) k x := by
  funext a
  by_cases h : a = k
  · subst h; simp [rA]
  · simp [rA, Function.update, h]

theorem mA_update (S : CStk A B) (k : A.K) (x : List (A.Γ k)) (SA) :
    mA (Function.update S (.inl k) x) SA = mA S SA := by
  funext c; rcases c with a | y
  · rfl
  · simp [mA, Function.update]

theorem stepAux_liftA (q : TM2.Stmt A.Γ A.Λ A.σ) (v : A.σ) (w : B.σ × Option (B.Γ B.k₀))
    (S : CStk A B) :
    TM2.stepAux (liftA A B q) (v, w) S =
      (⟨lA (TM2.stepAux q v (rA S)).l, ((TM2.stepAux q v (rA S)).var, w),
        mA S (TM2.stepAux q v (rA S)).stk⟩ : CCfg A B) := by
  induction q generalizing v S with
  | push k g q ih =>
    simp only [liftA, TM2.stepAux]; rw [ih, rA_update, mA_update]; rfl
  | peek k g q ih => simp only [liftA, TM2.stepAux]; rw [ih]; rfl
  | pop k g q ih =>
    simp only [liftA, TM2.stepAux]; rw [ih, rA_update, mA_update]; rfl
  | load g q ih => simp only [liftA, TM2.stepAux]; rw [ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftA, TM2.stepAux]; cases p v <;> simp [ih₁, ih₂]
  | goto l => simp only [liftA, TM2.stepAux, lA]; congr 1; funext c; rcases c <;> rfl
  | halt => simp only [liftA, TM2.stepAux, lA]; congr 1; funext c; rcases c <;> rfl

/-! ## Lifting `B` -/

def rB (S : CStk A B) : ∀ b : B.K, List (B.Γ b) := fun b => S (.inr (.inl b))

def mB (S : CStk A B) (SB : ∀ b : B.K, List (B.Γ b)) : CStk A B
  | .inl a => S (.inl a)
  | .inr (.inl b) => SB b
  | .inr (.inr u) => S (.inr (.inr u))

def lB : Option B.Λ → Option (CΛ A B)
  | none => none
  | some l => some (.inr (.inl l))

theorem rB_update (S : CStk A B) (k : B.K) (x : List (B.Γ k)) :
    rB (Function.update S (.inr (.inl k)) x) = Function.update (rB S) k x := by
  funext b
  by_cases h : b = k
  · subst h; simp [rB]
  · simp [rB, Function.update, h]

theorem mB_update (S : CStk A B) (k : B.K) (x : List (B.Γ k)) (SB) :
    mB (Function.update S (.inr (.inl k)) x) SB = mB S SB := by
  funext c; rcases c with a | b | u
  · simp [mB, Function.update]
  · rfl
  · simp [mB, Function.update]

theorem stepAux_liftB (q : TM2.Stmt B.Γ B.Λ B.σ) (a : A.σ) (v : B.σ) (o : Option (B.Γ B.k₀))
    (S : CStk A B) :
    TM2.stepAux (liftB A B q) (a, v, o) S =
      (⟨lB (TM2.stepAux q v (rB S)).l, (a, (TM2.stepAux q v (rB S)).var, o),
        mB S (TM2.stepAux q v (rB S)).stk⟩ : CCfg A B) := by
  induction q generalizing v S with
  | push k g q ih =>
    simp only [liftB, TM2.stepAux]; rw [ih, rB_update, mB_update]; rfl
  | peek k g q ih => simp only [liftB, TM2.stepAux]; rw [ih]; rfl
  | pop k g q ih =>
    simp only [liftB, TM2.stepAux]; rw [ih, rB_update, mB_update]; rfl
  | load g q ih => simp only [liftB, TM2.stepAux]; rw [ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftB, TM2.stepAux]; cases p v <;> simp [ih₁, ih₂]
  | goto l => simp only [liftB, TM2.stepAux, lB]; congr 1; funext c; rcases c with _ | _ | _ <;> rfl
  | halt => simp only [liftB, TM2.stepAux, lB]; congr 1; funext c; rcases c with _ | _ | _ <;> rfl

/-! ## Runs -/

/-- Lifting a run along a map that commutes with steps. -/
theorem iter_lift {α β : Type*} (f : α → Option α) (g : β → Option β) (L : α → β)
    (h : ∀ x y, f x = some y → g (L x) = some (L y)) :
    ∀ n a b, (flip bind f)^[n] (some a) = some b → (flip bind g)^[n] (some (L a)) = some (L b) := by
  intro n
  induction n with
  | zero => intro a b hab; simp only [Function.iterate_zero, id] at hab ⊢; rw [Option.some.inj hab]
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    change (flip bind f)^[n] (f a) = some b at hab
    change (flip bind g)^[n] (g (L a)) = some (L b)
    rcases hfa : f a with _ | a1
    · rw [hfa] at hab
      have : ∀ m, (flip bind f)^[m] (none : Option α) = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [this] at hab; cases hab
    · rw [hfa] at hab; rw [h a a1 hfa]; exact ih a1 b hab


/-- `A`'s configuration inside the composite (`B` idle, its stacks empty). -/
def LA (a : TM2.Cfg A.Γ A.Λ A.σ) : CCfg A B :=
  ⟨lA a.l, (a.var, B.initialState, none), mA (fun _ => []) a.stk⟩

theorem step_LA (x y : TM2.Cfg A.Γ A.Λ A.σ) (h : TM2.step A.m x = some y) :
    TM2.step (prog A B f) (LA x) = some (LA y) := by
  rcases x with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [LA, lA, TM2.step, prog]
    rw [stepAux_liftA]
    rfl

/-- `B`'s configuration inside the composite (`A` finished, its stacks empty). -/
def LB (b : TM2.Cfg B.Γ B.Λ B.σ) : CCfg A B :=
  ⟨lB b.l, (A.initialState, b.var, none), mB (fun _ => []) b.stk⟩

theorem step_LB (x y : TM2.Cfg B.Γ B.Λ B.σ) (h : TM2.step B.m x = some y) :
    TM2.step (prog A B f) (LB x) = some (LB y) := by
  rcases x with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [LB, lB, TM2.step, prog]
    rw [stepAux_liftB]
    rfl

/-! ## The transfer -/

/-- `n` steps of the composite. -/
def run (n : ℕ) (c : CCfg A B) : Option (CCfg A B) := (flip bind (TM2.step (prog A B f)))^[n] (some c)

theorem run_succ (n : ℕ) (a b : CCfg A B) (h : TM2.step (prog A B f) a = some b) :
    run f (n + 1) a = run f n b := by
  simp only [run, Function.iterate_succ_apply, flip]; exact congrArg _ h

theorem run_add (m n : ℕ) (a b : CCfg A B) (h : run f m a = some b) :
    run f (n + m) a = run f n b := by
  simp only [run, Function.iterate_add_apply] at h ⊢; rw [h]

abbrev t0 : Option (CΛ A B) := some (.inr (.inr 0))
abbrev t1 : Option (CΛ A B) := some (.inr (.inr 1))

theorem x0_nil (x : A.σ) (y : B.σ) (o) (S : CStk A B) (hS : S (.inl A.k₁) = []) :
    TM2.step (prog A B f) (⟨t0, (x, y, o), S⟩ : CCfg A B) = some ⟨t1, (x, y, none), S⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none]
  simp [Function.update_eq_self_iff, hS]

theorem x0_cons (x : A.σ) (y : B.σ) (o) (S : CStk A B) (a) (L : List (A.Γ A.k₁))
    (hS : S (.inl A.k₁) = a :: L) :
    TM2.step (prog A B f) (⟨t0, (x, y, o), S⟩ : CCfg A B) = some ⟨t0, (x, y, some (f a)),
      Function.update (Function.update S (.inl A.k₁) L) (tmp A B) (f a :: S (tmp A B))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_cons, List.tail_cons, Option.map_some]
  simp [Function.update]

theorem xfer0 (L : List (A.Γ A.k₁)) : ∀ (x : A.σ) (y : B.σ) (o) (S : CStk A B),
    S (.inl A.k₁) = L →
    ∃ S', run f (L.length + 1) ⟨t0, (x, y, o), S⟩ = some ⟨t1, (x, y, none), S'⟩ ∧
      S' (.inl A.k₁) = [] ∧
      (S' (tmp A B) : List (B.Γ B.k₀)) = (L.map f).reverse ++ (S (tmp A B) : List (B.Γ B.k₀)) ∧
      ∀ s, s ≠ .inl A.k₁ → s ≠ tmp A B → S' s = S s := by
  induction L with
  | nil =>
    intro x y o S hS
    exact ⟨S, by rw [List.length_nil, run_succ f 0 _ _ (x0_nil f x y o S hS)]; rfl, hS, by simp,
      fun _ _ _ => rfl⟩
  | cons a L ih =>
    intro x y o S hS
    have hne : (Sum.inl A.k₁ : CK A B) ≠ tmp A B := by simp
    obtain ⟨S', hr, h1, h2, h3⟩ := ih x y (some (f a))
      (Function.update (Function.update S (.inl A.k₁) L) (tmp A B) (f a :: S (tmp A B)))
      (by simp [Function.update, hne])
    refine ⟨S', ?_, h1, ?_, fun s a1 a2 => ?_⟩
    · rw [List.length_cons, run_succ f _ _ _ (x0_cons f x y o S a L hS), hr]
    · rw [h2]; simp [Function.update]
    · rw [h3 s a1 a2]; simp [Function.update, a1, a2]

theorem x1_nil (x : A.σ) (y : B.σ) (o) (S : CStk A B) (hS : S (tmp A B) = []) :
    TM2.step (prog A B f) (⟨t1, (x, y, o), S⟩ : CCfg A B) =
      some ⟨some (.inr (.inl B.main)), (x, y, none), S⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_nil, List.tail_nil]
  simp [Function.update_eq_self_iff, hS]

theorem x1_cons (x : A.σ) (y : B.σ) (o) (S : CStk A B) (a : B.Γ B.k₀) (L : List (B.Γ B.k₀))
    (hS : (S (tmp A B) : List (B.Γ B.k₀)) = a :: L) :
    TM2.step (prog A B f) (⟨t1, (x, y, o), S⟩ : CCfg A B) = some ⟨t1, (x, y, some a),
      Function.update (Function.update S (tmp A B) L) (.inr (.inl B.k₀))
        (a :: (S (.inr (.inl B.k₀)) : List (B.Γ B.k₀)))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_cons, List.tail_cons]
  simp [Function.update]

theorem xfer1 (L : List (B.Γ B.k₀)) : ∀ (x : A.σ) (y : B.σ) (o) (S : CStk A B),
    (S (tmp A B) : List (B.Γ B.k₀)) = L →
    ∃ S', run f (L.length + 1) ⟨t1, (x, y, o), S⟩ =
        some ⟨some (.inr (.inl B.main)), (x, y, none), S'⟩ ∧
      S' (tmp A B) = [] ∧
      (S' (.inr (.inl B.k₀)) : List (B.Γ B.k₀)) = L.reverse ++ (S (.inr (.inl B.k₀)) : List (B.Γ B.k₀)) ∧
      ∀ s, s ≠ tmp A B → s ≠ .inr (.inl B.k₀) → S' s = S s := by
  induction L with
  | nil =>
    intro x y o S hS
    exact ⟨S, by rw [List.length_nil, run_succ f 0 _ _ (x1_nil f x y o S hS)]; rfl, hS, by simp,
      fun _ _ _ => rfl⟩
  | cons a L ih =>
    intro x y o S hS
    have hne : tmp A B ≠ (.inr (.inl B.k₀) : CK A B) := by simp
    obtain ⟨S', hr, h1, h2, h3⟩ := ih x y (some a)
      (Function.update (Function.update S (tmp A B) L) (.inr (.inl B.k₀))
        (a :: (S (.inr (.inl B.k₀)) : List (B.Γ B.k₀))))
      (by simp [Function.update, hne])
    refine ⟨S', ?_, h1, ?_, fun s a1 a2 => ?_⟩
    · rw [List.length_cons, run_succ f _ _ _ (x1_cons f x y o S a L hS), hr]
    · rw [h2]; simp [Function.update]
    · rw [h3 s a1 a2]; simp [Function.update, a1, a2]

/-! ## Initial and final configurations -/

theorem initList_self (M : FinTM2) (l : List (M.Γ M.k₀)) : (initList M l).stk M.k₀ = l := by
  simp [initList]

theorem initList_ne (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) (h : k ≠ M.k₀) :
    (initList M l).stk k = [] := by
  simp [initList, h]

theorem haltList_self (M : FinTM2) (l : List (M.Γ M.k₁)) : (haltList M l).stk M.k₁ = l := by
  simp [haltList]

theorem haltList_ne (M : FinTM2) (l : List (M.Γ M.k₁)) (k : M.K) (h : k ≠ M.k₁) :
    (haltList M l).stk k = [] := by
  simp [haltList, h]

theorem init_eq (l : List (A.Γ A.k₀)) :
    (initList (tm A B f) l : CCfg A B) = LA (B := B) (initList A l) := by
  simp only [LA, lA]
  refine TM2.Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, ?_⟩
  funext k
  rcases k with a | b | u
  · by_cases h : a = A.k₀
    · subst h; rw [show mA (fun _ => []) (initList A l).stk (.inl A.k₀) = (initList A l).stk A.k₀ from rfl,
        initList_self]
      exact initList_self (tm A B f) l
    · rw [show mA (fun _ => []) (initList A l).stk (.inl a) = (initList A l).stk a from rfl,
        initList_ne A l a h]
      exact initList_ne (tm A B f) l (.inl a) (by simpa [tm] using h)
  · exact initList_ne (tm A B f) l (.inr (.inl b)) (by simp [tm])
  · exact initList_ne (tm A B f) l (.inr (.inr u)) (by simp [tm])

theorem halt_eq (l : List (B.Γ B.k₁)) :
    LB (A := A) (haltList B l) = (haltList (tm A B f) l : CCfg A B) := by
  simp only [LB, lB]
  refine TM2.Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, ?_⟩
  funext k
  rcases k with a | b | u
  · exact (haltList_ne (tm A B f) l (.inl a) (by simp [tm])).symm
  · by_cases h : b = B.k₁
    · subst h
      rw [show mB (fun _ => []) (haltList B l).stk (.inr (.inl B.k₁)) = (haltList B l).stk B.k₁ from rfl,
        haltList_self]
      exact (haltList_self (tm A B f) l).symm
    · rw [show mB (fun _ => []) (haltList B l).stk (.inr (.inl b)) = (haltList B l).stk b from rfl,
        haltList_ne B l b h]
      exact (haltList_ne (tm A B f) l (.inr (.inl b)) (by simpa [tm] using h)).symm
  · exact (haltList_ne (tm A B f) l (.inr (.inr u)) (by simp [tm])).symm

/-! ## The composition theorem -/

/-- If `A` outputs `l'` on `l` within `m₁` steps and `B` outputs `l''` on `l'` (mapped by `f`)
within `m₂` steps, the composite outputs `l''` on `l` within `m₂ + (2|l'| + 2) + m₁` steps. -/
theorem compose (l : List (A.Γ A.k₀)) (l' : List (A.Γ A.k₁)) (l'' : List (B.Γ B.k₁)) (m₁ m₂ : ℕ)
    (hA : TM2OutputsInTime A l (some l') m₁) (hB : TM2OutputsInTime B (l'.map f) (some l'') m₂) :
    Nonempty (TM2OutputsInTime (tm A B f) l (some l'') (m₂ + (2 * l'.length + 2) + m₁)) := by
  -- phase A
  have rA : run f hA.steps (initList (tm A B f) l) = some (LA (haltList A l')) := by
    rw [init_eq]
    exact iter_lift _ _ _ (step_LA f) _ _ _ hA.evals_in_steps
  -- the configuration after A
  set S1 := mA (B := B) (fun _ => []) (haltList A l').stk with hS1
  have hLA : (LA (B := B) (haltList A l') : CCfg A B) = ⟨t0, (A.initialState, B.initialState, none), S1⟩ := rfl
  rw [hLA] at rA
  have h1k : S1 (.inl A.k₁) = l' := haltList_self A l'
  obtain ⟨S2, r2, h2k, h2t, h2o⟩ := xfer0 f l' A.initialState B.initialState none S1 h1k
  have h1t : (S1 (tmp A B) : List (B.Γ B.k₀)) = [] := rfl
  rw [h1t, List.append_nil] at h2t
  obtain ⟨S3, r3, h3t, h3b, h3o⟩ := xfer1 f _ A.initialState B.initialState none S2 h2t
  -- the configuration before B
  have hS3 : (⟨some (.inr (.inl B.main)), (A.initialState, B.initialState, none), S3⟩ : CCfg A B) =
      LB (initList B (l'.map f)) := by
    simp only [LB, lB]
    refine TM2.Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, ?_⟩
    funext k
    rcases k with a | b | u
    · rw [h3o _ (by simp) (by simp)]
      by_cases ha : a = A.k₁
      · subst ha; exact h2k
      · rw [h2o _ (by simpa using ha) (by simp)]; exact haltList_ne A l' a ha
    · show S3 (.inr (.inl b)) = (initList B (l'.map f)).stk b
      by_cases hb : b = B.k₀
      · subst hb
        rw [initList_self]
        have : (S2 (.inr (.inl B.k₀)) : List (B.Γ B.k₀)) = [] := by
          rw [h2o _ (by simp) (by simp)]; rfl
        rw [h3b, this]; simp
      · rw [h3o _ (by simp) (by simpa using hb), h2o _ (by simp) (by simp), initList_ne B _ b hb]; rfl
    · exact h3t
  rw [hS3] at r3
  -- phase B
  have rB : run f hB.steps (LB (A := A) (initList B (l'.map f))) = some (LB (haltList B l'')) :=
    iter_lift _ _ _ (step_LB f) _ _ _ hB.evals_in_steps
  rw [halt_eq f] at rB
  -- chain
  have r12 : run f ((l'.length + 1) + hA.steps) (initList (tm A B f) l) =
      some ⟨t1, (A.initialState, B.initialState, none), S2⟩ := by
    rw [run_add f _ _ _ _ rA]; exact r2
  have r123 : run f (((l'.map f).reverse.length + 1) + ((l'.length + 1) + hA.steps))
      (initList (tm A B f) l) = some (LB (initList B (l'.map f))) := by
    rw [run_add f _ _ _ _ r12]; exact r3
  have r1234 : run f (hB.steps + (((l'.map f).reverse.length + 1) + ((l'.length + 1) + hA.steps)))
      (initList (tm A B f) l) = some (haltList (tm A B f) l'') := by
    rw [run_add f _ _ _ _ r123]; exact rB
  refine ⟨⟨⟨_, r1234⟩, ?_⟩⟩
  have := hA.steps_le_m; have := hB.steps_le_m
  simp only [List.length_reverse, List.length_map]
  omega


/-! ## Composing computable functions -/

theorem outputsInTime_mono {M : FinTM2} {l : List (M.Γ M.k₀)} {o} {m m' : ℕ}
    (h : TM2OutputsInTime M l o m) (hm : m ≤ m') : Nonempty (TM2OutputsInTime M l o m') :=
  ⟨⟨h.toEvalsTo, h.steps_le_m.trans hm⟩⟩

/-- Composition of time-bounded `TM2` computable functions. The intermediate encoding has length
at most `len n` on inputs of length `n`, and the second machine's time bound is monotone. -/
theorem computable_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f₁ : α → β} {f₂ : β → γ}
    (h₁ : TM2ComputableInTime ea eb f₁) (h₂ : TM2ComputableInTime eb ec f₂)
    [Inhabited (h₂.tm.Γ h₂.tm.k₀)] (len : ℕ → ℕ)
    (hlen : ∀ a, (eb (f₁ a)).length ≤ len (ea a).length) (hmono : Monotone h₂.time) :
    ∃ h : TM2ComputableInTime ea ec (f₂ ∘ f₁),
      ∀ n, h.time n = h₂.time (len n) + (2 * len n + 2) + h₁.time n := by
  classical
  let g : h₁.tm.Γ h₁.tm.k₁ → h₂.tm.Γ h₂.tm.k₀ := h₂.inputAlphabet.symm ∘ h₁.outputAlphabet
  have key : ∀ a, Nonempty (TM2OutputsInTime (tm h₁.tm h₂.tm g)
      (List.map h₁.inputAlphabet.invFun (ea a))
      (some (List.map h₂.outputAlphabet.invFun (ec (f₂ (f₁ a)))))
      (h₂.time (len (ea a).length) + (2 * len (ea a).length + 2) + h₁.time (ea a).length)) := by
    intro a
    have hA := h₁.outputsFun a
    have hmap : (List.map h₁.outputAlphabet.invFun (eb (f₁ a))).map g =
        List.map h₂.inputAlphabet.invFun (eb (f₁ a)) := by
      simp [g, List.map_map, Function.comp_def]
    have hB := h₂.outputsFun (f₁ a)
    rw [← hmap] at hB
    obtain ⟨hc⟩ := compose g _ _ _ _ _ hA hB
    refine outputsInTime_mono hc ?_
    have h1 := hlen a
    have h2 := hmono h1
    simp only [List.length_map]
    omega
  refine ⟨⟨⟨tm h₁.tm h₂.tm g, h₁.inputAlphabet, h₂.outputAlphabet⟩,
    fun n => h₂.time (len n) + (2 * len n + 2) + h₁.time n,
    fun a => Classical.choice (key a)⟩, fun n => rfl⟩

end WeakETHBridge.Compose

#print axioms WeakETHBridge.Compose.compose
#print axioms WeakETHBridge.Compose.computable_comp

/-! # Stage C2a: the re-encoding as a function, and its properties -/

namespace WeakETHBridge.Chunks

theorem go_spec {α : Type*} (n : ℕ) : ∀ (xs : List α) (a : Array α) (b : Array (List α)),
    1 ≤ a.size → a.size ≤ n → (∀ c ∈ b.toList, 1 ≤ c.length ∧ c.length ≤ n) →
    (List.toChunks.go n xs a b).flatten = b.toList.flatten ++ a.toList ++ xs ∧
      ∀ c ∈ List.toChunks.go n xs a b, 1 ≤ c.length ∧ c.length ≤ n := by
  intro xs
  induction xs with
  | nil =>
    intro a b h1 h2 hb
    simp only [List.toChunks.go, Array.toList_push, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_singleton]
    refine ⟨trivial, fun c hc => ?_⟩
    rcases hc with hc | rfl
    · exact hb c hc
    · simp only [Array.length_toList]; exact ⟨h1, h2⟩
  | cons x xs ih =>
    intro a b h1 h2 hb
    simp only [List.toChunks.go]
    split
    · next h =>
      have hs : a.size = n := by simpa using h
      obtain ⟨e, he⟩ := ih ((Array.mkEmpty n).push x) (b.push a.toList) (by simp) (by simp; omega)
        (by
          intro c hc
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hb c hc
          · simp only [Array.length_toList]; exact ⟨h1, h2⟩)
      refine ⟨?_, he⟩
      rw [e]; simp
    · next h =>
      have hs : a.size ≠ n := by simpa using h
      obtain ⟨e, he⟩ := ih (a.push x) b (by simp) (by simp; omega) hb
      refine ⟨?_, he⟩
      rw [e]; simp

theorem toChunks_spec {α : Type*} (n : ℕ) (hn : 0 < n) (xs : List α) :
    (xs.toChunks n).flatten = xs ∧ ∀ c ∈ xs.toChunks n, 1 ≤ c.length ∧ c.length ≤ n := by
  cases xs with
  | nil => simp [List.toChunks]
  | cons x xs =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e, he⟩ := go_spec (k + 1) xs #[x] #[] (by simp) (by simp) (by simp)
    refine ⟨?_, he⟩
    show (List.toChunks.go (k + 1) xs #[x] #[]).flatten = _
    rw [e]; simp

end WeakETHBridge.Chunks

namespace WeakETHBridge.ReEnc

open OMA.S_weak_exponential_time_hypothesis OAI.Algorithms.SubexponentialSAT
open OAI.Computability.MultitapeWeakETH

/-- Occurring variable indices, sorted, without repetition. -/
def vars (F : List (List Lit)) : List ℕ := ((F.flatten.map Prod.snd).toFinset).sort (· ≤ ·)

theorem vars_nodup (F : List (List Lit)) : (vars F).Nodup := Finset.sort_nodup _ _

theorem mem_vars {F : List (List Lit)} {i : ℕ} : i ∈ vars F ↔ ∃ C ∈ F, ∃ l ∈ C, l.2 = i := by
  simp [vars, List.mem_flatten]

/-- The new name of an occurring variable. -/
def ren (F : List (List Lit)) (i : ℕ) (h : i ∈ vars F) : Fin (vars F).length :=
  ⟨(vars F).idxOf i, List.idxOf_lt_length_iff.2 h⟩

theorem ren_get (F : List (List Lit)) (i : ℕ) (h : i ∈ vars F) :
    (vars F).get (ren F i h) = i := by
  simp [ren, List.get_eq_getElem, List.getElem_idxOf]

/-- A clause after renaming. -/
def clause (F : List (List Lit)) (C : List Lit) (hC : C ∈ F) : SAT.Clause (Fin (vars F).length) :=
  (C.attach.map fun l => (⟨ren F l.1.2 (mem_vars.2 ⟨C, hC, l.1, l.2, rfl⟩), l.1.1⟩ :
    SAT.Literal (Fin (vars F).length))).toFinset

/-- The renamed formula. -/
def cnf (F : List (List Lit)) : SAT.CNF (Fin (vars F).length) :=
  (F.attach.map fun C => clause F C.1 C.2).toFinset

theorem mem_clause {F : List (List Lit)} {C : List Lit} {hC : C ∈ F}
    {x : SAT.Literal (Fin (vars F).length)} :
    x ∈ clause F C hC ↔ ∃ (l : Lit) (hl : l ∈ C),
      x = ⟨ren F l.2 (mem_vars.2 ⟨C, hC, l, hl, rfl⟩), l.1⟩ := by
  simp only [clause, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩

theorem mem_cnf {F : List (List Lit)} {D : SAT.Clause (Fin (vars F).length)} :
    D ∈ cnf F ↔ ∃ (C : List Lit) (hC : C ∈ F), D = clause F C hC := by
  simp only [cnf, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨C, hC, rfl⟩; exact ⟨C, hC, rfl⟩
  · rintro ⟨C, hC, rfl⟩; exact ⟨C, hC, rfl⟩

/-- Renaming preserves satisfiability. -/
theorem sat_iff (F : List (List Lit)) :
    (∃ a : ℕ → Bool, ∀ C ∈ F, ∃ l ∈ C, a l.2 = l.1) ↔ SAT.Satisfiable (cnf F) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a ((vars F).get j), ?_⟩
    unfold SAT.CNF.eval
    rw [decide_eq_true_iff]
    intro D hD
    unfold SAT.Clause.eval
    rw [decide_eq_true_iff]
    obtain ⟨C, hC, rfl⟩ := mem_cnf.1 hD
    obtain ⟨l, hl, hal⟩ := ha C hC
    refine ⟨_, mem_clause.2 ⟨l, hl, rfl⟩, ?_⟩
    have hg := ren_get F l.2 (mem_vars.2 ⟨C, hC, l, hl, rfl⟩)
    rw [List.get_eq_getElem] at hg
    simp [SAT.Literal.eval, hg, hal]
  · rintro ⟨a', ha'⟩
    refine ⟨fun i => if h : i ∈ vars F then a' (ren F i h) else false, fun C hC => ?_⟩
    unfold SAT.CNF.eval at ha'
    rw [decide_eq_true_iff] at ha'
    have h1 := ha' _ (mem_cnf.2 ⟨C, hC, rfl⟩)
    unfold SAT.Clause.eval at h1
    rw [decide_eq_true_iff] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    obtain ⟨l, hl, rfl⟩ := mem_clause.1 hx
    refine ⟨l, hl, ?_⟩
    have hm : l.2 ∈ vars F := mem_vars.2 ⟨C, hC, l, hl, rfl⟩
    simp only [dif_pos hm]
    simpa [SAT.Literal.eval] using hxe

theorem readUnary_len : ∀ (x : List Bool) (w : ℕ) (rest : List Bool),
    readUnary x = some (w, rest) → w + 1 + rest.length = x.length
  | [], _, _, h => by simp [readUnary] at h
  | false :: l, w, rest, h => by
    simp only [readUnary, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp; omega
  | true :: l, w, rest, h => by
    simp only [readUnary, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨w', r', h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have := readUnary_len l w' r' h1
    simp; omega

theorem length_le_flatten {α : Type*} (L : List (List α)) (h : ∀ c ∈ L, 1 ≤ c.length) :
    L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    have := h c (by simp); have := ih (fun d hd => h d (by simp [hd])); omega

/-- What a successful decode looks like: clauses of at most 3 literals, fewer literals than bits. -/
theorem decode_facts {x : List Bool} {F : List (List Lit)} (h : decode3CNF x = some F) :
    (∀ C ∈ F, 1 ≤ C.length ∧ C.length ≤ 3) ∧ F.flatten.length + 1 ≤ x.length := by
  unfold decode3CNF at h
  rcases hr : readUnary x with _ | ⟨w, rest⟩
  · simp [hr] at h
  have hlen := readUnary_len x w rest hr
  simp only [hr] at h
  dsimp only [bind, Option.bind] at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    subst h
    set lits : List Lit := (rest.toChunks (w + 1)).map fun c => (c.headD false, bitsToNat c.tail)
    obtain ⟨hf3, hl3⟩ := Chunks.toChunks_spec 3 (by norm_num) lits
    obtain ⟨hfr, hlr⟩ := Chunks.toChunks_spec (w + 1) (by omega) rest
    refine ⟨fun C hC => hl3 C hC, ?_⟩
    rw [hf3]
    have : lits.length ≤ rest.length := by
      simp only [lits, List.length_map]
      calc (rest.toChunks (w + 1)).length ≤ (rest.toChunks (w + 1)).flatten.length :=
            length_le_flatten _ (fun c hc => (hlr c hc).1)
        _ = rest.length := by rw [hfr]
    omega
  · simp only [Option.some.injEq] at h
    subst h; simp; omega

/-! ## Sizes -/

open Encoding

theorem card_clause_le (F : List (List Lit)) (C : List Lit) (hC : C ∈ F) :
    (clause F C hC).card ≤ C.length := by
  unfold clause
  exact (List.toFinset_card_le _).trans (by simp)

theorem width (F : List (List Lit)) (h : ∀ C ∈ F, C.length ≤ 3) : SAT.WidthAtMost 3 (cnf F) := by
  intro D hD
  obtain ⟨C, hC, rfl⟩ := mem_cnf.1 hD
  exact (card_clause_le F C hC).trans (h C hC)

theorem vars_length_le (F : List (List Lit)) : (vars F).length ≤ F.flatten.length := by
  unfold vars
  rw [Finset.length_sort]
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  simp [List.length_flatten, Function.comp_def]

theorem frame_length (xs : List Bool) : (frame xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [frame, List.foldr_cons] at ih ⊢; simp [ih]; omega

theorem encodeList_length {α : Type*} (enc : α → List Bool) (xs : List α) :
    (encodeList enc xs).length = 1 + (xs.map fun x => 2 * (enc x).length + 2).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [encodeList, List.length_cons, List.length_append, frame_length, ih, List.map_cons,
      List.sum_cons]
    omega

theorem sum_double (C : List ℕ) :
    (C.map fun q => 4 * q + 8).sum = 2 * (C.map fun q => 2 * q + 4).sum := by
  induction C with
  | nil => rfl
  | cons a C ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem clause_enc_length (C : List ℕ) :
    2 * (encodeList encodeNat C).length + 2 = 4 + (C.map fun q => 4 * q + 8).sum := by
  rw [encodeList_length, sum_double]
  have : (C.map fun x => 2 * (encodeNat x).length + 2) = C.map fun q => 2 * q + 4 := by
    congr 1; funext q; simp [encodeNat]; omega
  rw [this]; omega

/-- The encoded length (the identity is also in sturdy4days' review of PR #167973). -/
theorem encodeCNF_length {v : ℕ} (G : SAT.CNF (Fin v)) : (encodeCNF G).length =
    v + 2 + ((cnfNumbers G).map fun C => 4 + (C.map fun q => 4 * q + 8).sum).sum := by
  have hb : ∀ L : List (List ℕ), (encodeList (encodeList encodeNat) L).length =
      1 + (L.map fun C => 4 + (C.map fun q => 4 * q + 8).sum).sum := by
    intro L; rw [encodeList_length]; congr 2; exact List.map_congr_left (fun C _ => clause_enc_length C)
  simp only [encodeCNF, encodeCNFBody, List.length_append, hb, encodeNat, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem sum_toFinset_le {α : Type*} [DecidableEq α] (l : List α) (g : α → ℕ) :
    l.toFinset.sum g ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]; exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]; exact Nat.add_le_add_left ih _

theorem sum_image_le {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (g : α → β)
    (f : β → ℕ) : (s.image g).sum f ≤ s.sum (fun x => f (g x)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hg : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hg]; exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hg]; exact Nat.add_le_add_left ih _

theorem sum_sort {α : Type*} [DecidableEq α] [LinearOrder α] (s : Finset α) (f : α → ℕ) :
    ((s.sort (· ≤ ·)).map f).sum = s.sum f := by
  rw [← List.sum_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem clause_sum_le {v : ℕ} (D : SAT.Clause (Fin v)) :
    ((clauseNumbers D).map fun q => 4 * q + 8).sum ≤ D.card * (8 * v + 4) := by
  unfold clauseNumbers
  rw [sum_sort]
  refine (sum_image_le D literalCode (fun q => 4 * q + 8)).trans ?_
  refine (Finset.sum_le_card_nsmul D _ (8 * v + 4) ?_).trans (by simp)
  intro l _
  have := l.variable.isLt
  simp only [literalCode]
  split <;> omega

theorem cnf_sum_le {v : ℕ} (G : SAT.CNF (Fin v)) :
    ((cnfNumbers G).map fun C => 4 + (C.map fun q => 4 * q + 8).sum).sum ≤
      G.sum (fun D => 4 + D.card * (8 * v + 4)) := by
  unfold cnfNumbers
  rw [sum_sort]
  refine (sum_image_le G clauseNumbers _).trans ?_
  exact Finset.sum_le_sum (fun D _ => by have := clause_sum_le D; omega)

theorem sum_clause_terms (F : List (List Lit)) (k : ℕ) :
    (F.map fun C => 4 + C.length * k).sum = 4 * F.length + F.flatten.length * k := by
  induction F with
  | nil => simp
  | cons C F ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      List.length_cons, ih]; ring

theorem cnf_length_le (F : List (List Lit)) (h : ∀ C ∈ F, 1 ≤ C.length) :
    (encodeCNF (cnf F)).length ≤ 8 * F.flatten.length ^ 2 + 9 * F.flatten.length + 2 := by
  set n := F.flatten.length
  set v := (vars F).length
  have hv : v ≤ n := vars_length_le F
  rw [encodeCNF_length]
  have h1 := cnf_sum_le (cnf F)
  have h2 : (cnf F).sum (fun D => 4 + D.card * (8 * v + 4)) ≤
      ((F.attach.map fun C => clause F C.1 C.2).map fun D => 4 + D.card * (8 * v + 4)).sum :=
    sum_toFinset_le _ _
  have h3 : ((F.attach.map fun C => clause F C.1 C.2).map fun D => 4 + D.card * (8 * v + 4)).sum ≤
      (F.map fun C => 4 + C.length * (8 * v + 4)).sum := by
    rw [List.map_map]
    calc ((F.attach.map ((fun D => 4 + D.card * (8 * v + 4)) ∘ fun C => clause F C.1 C.2))).sum
        ≤ (F.attach.map fun C => 4 + C.1.length * (8 * v + 4)).sum := by
          apply List.sum_le_sum
          intro C _
          have := card_clause_le F C.1 C.2
          simp only [Function.comp]
          have := Nat.mul_le_mul_right (8 * v + 4) this
          omega
      _ = (F.map fun C => 4 + C.length * (8 * v + 4)).sum := by
          congr 1
          exact List.map_attach_eq_pmap.trans (by simp)
  have h4 : (F.map fun C => 4 + C.length * (8 * v + 4)).sum = 4 * F.length + n * (8 * v + 4) :=
    sum_clause_terms F (8 * v + 4)
  have h5 : F.length ≤ n := length_le_flatten F h
  have h6 : n * (8 * v + 4) ≤ n * (8 * n + 4) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-! ## The re-encoding -/

/-- The fixed unsatisfiable formula used for malformed inputs: one empty clause, no variables. -/
def bad : SAT.CNF (Fin 0) := {∅}

theorem bad_unsat : ¬ SAT.Satisfiable bad := by
  rintro ⟨a, ha⟩
  unfold SAT.CNF.eval at ha
  rw [decide_eq_true_iff] at ha
  have h := ha ∅ (Finset.mem_singleton_self _)
  unfold SAT.Clause.eval at h
  rw [decide_eq_true_iff] at h
  simp at h

theorem bad_width : SAT.WidthAtMost 3 bad := by
  intro C hC; rw [Finset.mem_singleton.1 hC]; simp

/-- The formula a site input is re-encoded as. -/
def out (x : List Bool) : Σ v, SAT.CNF (Fin v) :=
  match decode3CNF x with
  | none => ⟨0, bad⟩
  | some F => ⟨(vars F).length, cnf F⟩

/-- **The re-encoding**: site input ↦ OpenAI encoding of the renamed formula. -/
def reenc (x : List Bool) : List Bool := encodeCNF (out x).2

theorem out_answer (x : List Bool) : satAnswer (out x).1 (out x).2 = threeSATDec x := by
  unfold satAnswer threeSATDec
  rw [decide_eq_decide]
  unfold out ThreeSAT
  rcases h : decode3CNF x with _ | F
  · simp only
    constructor
    · intro hs; exact absurd hs bad_unsat
    · rintro ⟨F, hF, -⟩; cases hF
  · simp only [Option.some.injEq]
    rw [← sat_iff]
    constructor
    · intro hs; exact ⟨F, rfl, hs⟩
    · rintro ⟨F', rfl, hs⟩; exact hs

theorem out_width (x : List Bool) : SAT.WidthAtMost 3 (out x).2 := by
  unfold out
  rcases h : decode3CNF x with _ | F
  · exact bad_width
  · exact width F (fun C hC => ((decode_facts h).1 C hC).2)

theorem out_vars (x : List Bool) : (out x).1 ≤ x.length := by
  unfold out
  rcases h : decode3CNF x with _ | F
  · exact Nat.zero_le _
  · have := (decode_facts h).2; have := vars_length_le F; simp only; omega

theorem bad_length : (encodeCNF bad).length = 6 := by
  rw [encodeCNF_length]
  have : cnfNumbers bad = [[]] := by
    simp [cnfNumbers, bad, clauseNumbers]
  rw [this]; rfl

theorem reenc_length (x : List Bool) (hx : x ≠ []) : (reenc x).length ≤ (x.length + 1) ^ 3 := by
  have hL : 1 ≤ x.length := List.length_pos_iff.2 hx
  unfold reenc out
  rcases h : decode3CNF x with _ | F
  · simp only; rw [bad_length]
    have : 2 ^ 3 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · simp only
    obtain ⟨hc, hn⟩ := decode_facts h
    refine (cnf_length_le F (fun C hC => (hc C hC).1)).trans ?_
    set n := F.flatten.length
    have h1 : (n + 2) ^ 3 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : 8 * n ^ 2 + 9 * n + 2 ≤ (n + 2) ^ 3 := by
      rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · interval_cases n <;> norm_num
      · have := Nat.mul_le_mul_left (n * n) hn2
        nlinarith
    omega

theorem reenc_nil : reenc [] = encodeCNF bad := by
  unfold reenc out; rfl

end WeakETHBridge.ReEnc

/-! # Stage C2b: only the computability of `reenc` remains -/

namespace WeakETHBridge

open OMA.S_weak_exponential_time_hypothesis OAI.DepthThreeLowerBound
open OAI.Algorithms.SubexponentialSAT OAI.Computability.MultitapeWeakETH
open Computability Turing

/-- **Re-encoder hypothesis.** The explicit function `ReEnc.reenc` (site 3-CNF encoding ↦ OpenAI's
`encodeCNF` of the renamed formula; malformed inputs ↦ a fixed unsatisfiable formula) is computable by a
Mathlib `TM2` machine in polynomial time. -/
def ReencoderHypothesis : Prop :=
  ∃ (R : TM2ComputableInTime (id : List Bool → List Bool) (id : List Bool → List Bool) ReEnc.reenc)
    (c d : ℕ), ∀ n, R.time n ≤ c * (n + 1) ^ d

theorem halt_unique {M : FiniteMultiTapeMachine} {x : M.Cfg} {k k' : ℕ} {c c' : M.Cfg}
    (h : runSteps M.step k (some x) = some c) (hc : M.step c = none)
    (h' : runSteps M.step k' (some x) = some c') (hc' : M.step c' = none) : k = k' := by
  have key : ∀ {k k' : ℕ} {c c' : M.Cfg}, runSteps M.step k (some x) = some c → M.step c = none →
      runSteps M.step k' (some x) = some c' → k' ≤ k := by
    intro k k' c c' h hc h'
    by_contra hlt
    push_neg at hlt
    obtain ⟨j, rfl⟩ : ∃ j, k' = j + (k + 1) := ⟨k' - (k + 1), by omega⟩
    have : runSteps M.step (j + (k + 1)) (some x) = none := by
      unfold runSteps at h ⊢
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', h]
      simp only [Option.bind_some, hc]
      exact Sim.runSteps_none j
    rw [this] at h'; cases h'
  exact le_antisymm (key h' hc' h) (key h hc h')

/-- **Stage C2b.** The re-encoder hypothesis implies the simulation hypothesis of Stage A:
compose the re-encoder with the Stage B simulator `Sim.tm M`, input by input (`Compose.compose`). -/
theorem simulationHypothesis_of_reencoder (hR : ReencoderHypothesis) : SimulationHypothesis := by
  classical
  obtain ⟨R, c, d, hRt⟩ := hR
  intro M
  haveI : Inhabited ((Sim.tm M).Γ (Sim.tm M).k₀) := ⟨(false : Bool)⟩
  let P : ℕ → Prop := fun k => ∃ cf, runSteps M.step k
    (some (M.init (Encoding.encodeCNF ReEnc.bad))) = some cf ∧ M.step cf = none
  let tb : ℕ := if h : ∃ k, P k then Nat.find h else 0
  let K := 2 * Fintype.card M.K + 4
  refine ⟨3 * K + c + K * (tb + 7) + 18, 3 + d, fun T hT hM => ?_⟩
  let timeF : ℕ → ℕ := fun L => K * (T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1) + 2 * (L + 1) ^ 3 + 2 +
    R.time L + K * (tb + 7) + 14
  have run : ∀ x : List Bool, Nonempty (TM2OutputsInTime
      (Compose.tm R.tm (Sim.tm M) R.outputAlphabet) (List.map R.inputAlphabet.invFun x)
      (some [threeSATDec x]) (timeF x.length)) := by
    intro x
    obtain ⟨t, ht, k, hk, cf, hr, hn, hacc⟩ := hM (ReEnc.out x).1 (ReEnc.out x).2 (ReEnc.out_width x)
    have hk' : MultiTapeHaltsIn M (ReEnc.reenc x) (satAnswer (ReEnc.out x).1 (ReEnc.out x).2) k :=
      ⟨k, le_rfl, cf, hr, hn, hacc⟩
    obtain ⟨hB⟩ := Sim.simulate M _ _ k hk'
    have hA := R.outputsFun x
    simp only [id] at hA
    have hmap : (List.map R.outputAlphabet.invFun (ReEnc.reenc x)).map R.outputAlphabet =
        ReEnc.reenc x := by
      simp [List.map_map, Function.comp_def]
    rw [← hmap] at hB
    obtain ⟨hc⟩ := Compose.compose (A := R.tm) (B := Sim.tm M) (fun g => (R.outputAlphabet g : Bool))
      (List.map R.inputAlphabet.invFun x) (List.map R.outputAlphabet.invFun (ReEnc.reenc x))
      [satAnswer (ReEnc.out x).1 (ReEnc.out x).2] (R.time x.length) _ hA hB
    rw [ReEnc.out_answer] at hc
    refine Compose.outputsInTime_mono hc ?_
    simp only [List.length_map, timeF]
    by_cases hx : x = []
    · subst hx
      have hlen : (ReEnc.reenc []).length = 6 := by rw [ReEnc.reenc_nil, ReEnc.bad_length]
      have hP : P k := ⟨cf, by rw [← ReEnc.reenc_nil]; exact hr, hn⟩
      have hex : ∃ k, P k := ⟨k, hP⟩
      have hkt : k = tb := by
        simp only [tb, dif_pos hex]
        obtain ⟨cf', h1, h2⟩ := Nat.find_spec hex
        exact halt_unique (by rw [← ReEnc.reenc_nil]; exact hr) hn h1 h2 |>.trans rfl
      rw [hlen, ← hkt]
      simp only [List.length_nil]
      have : (2 * Fintype.card M.K + 4) * (k + 6 + 1) = K * (k + 7) := by simp only [K]
      omega
    · have hlen := ReEnc.reenc_length x hx
      have hv := ReEnc.out_vars x
      have hkT : k ≤ T x.length ((x.length + 1) ^ 3) :=
        hk.trans (ht.trans (hT _ _ _ _ hv hlen))
      have : (2 * Fintype.card M.K + 4) * (k + (ReEnc.reenc x).length + 1) ≤
          K * (T x.length ((x.length + 1) ^ 3) + (x.length + 1) ^ 3 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  refine ⟨⟨⟨Compose.tm R.tm (Sim.tm M) R.outputAlphabet, R.inputAlphabet, Equiv.refl Bool⟩,
    timeF, fun x => Classical.choice (run x)⟩, fun L => ?_⟩
  -- the polynomial bound
  show (timeF L : ℕ) ≤ (3 * K + c + K * (tb + 7) + 18) * (T L ((L + 1) ^ 3) + L + 1) ^ (3 + d)
  set X := T L ((L + 1) ^ 3) + L + 1 with hX
  set Y := X ^ (3 + d) with hY
  have hX1 : 1 ≤ X := by omega
  have hX3 : X ^ 3 ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hXd : X ^ d ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hXX : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
  have hL3 : (L + 1) ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hLd : (L + 1) ^ d ≤ X ^ d := Nat.pow_le_pow_left (by omega) d
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ hX1
  have A1 : K * (T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1) ≤ 3 * (K * Y) := by
    have : T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1 ≤ 3 * Y := by omega
    calc K * (T L ((L + 1) ^ 3) + (L + 1) ^ 3 + 1) ≤ K * (3 * Y) := Nat.mul_le_mul_left _ this
      _ = 3 * (K * Y) := by ring
  have A2 : R.time L ≤ c * Y :=
    (hRt L).trans (Nat.mul_le_mul_left _ (hLd.trans hXd))
  have A3 : K * (tb + 7) ≤ K * (tb + 7) * Y := Nat.le_mul_of_pos_right _ hY1
  have E : (3 * K + c + K * (tb + 7) + 18) * Y = 3 * (K * Y) + c * Y + K * (tb + 7) * Y + 18 * Y := by
    ring
  rw [E]
  simp only [timeF]
  omega

/-- **The bridge after Stage C2b**: only the re-encoder's polynomial-time computability is assumed. -/
theorem siteWeakETH_implies_openAI_WeakETH'' (hR : ReencoderHypothesis) : SiteWeakETH → WeakETH :=
  siteWeakETH_implies_openAI_WeakETH (simulationHypothesis_of_reencoder hR)


end WeakETHBridge

#print axioms WeakETHBridge.simulationHypothesis_of_reencoder
#print axioms WeakETHBridge.siteWeakETH_implies_openAI_WeakETH''

/-! # Stage C2c (part 1): the re-encoder's pieces in polynomial time -/

namespace WeakETHBridge.Poly

open Groundwork Groundwork.PolyT OMA.S_weak_exponential_time_hypothesis

set_option autoImplicit false

/-- `readUnary` without recursion. -/
def readUnary' (x : List Bool) : Option (ℕ × List Bool) :=
  if (x.dropWhile (· = true)).isEmpty then none
  else some ((x.takeWhile (· = true)).length, (x.dropWhile (· = true)).tail)

theorem readUnary_eq (x : List Bool) : readUnary x = readUnary' x := by
  induction x with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [readUnary, readUnary']
    · simp only [readUnary, ih, readUnary']
      split <;> simp_all

theorem polyT_readUnary : PolyT readUnary := by
  refine PolyT.congr (f := readUnary') ?_ (fun x => (readUnary_eq x).symm)
  unfold readUnary'
  fun_prop

theorem bval_append_single (r : List Bool) (b : Bool) :
    bval (r ++ [b]) = bval r + b.toNat * 2 ^ r.length := by
  induction r with
  | nil => cases b <;> rfl
  | cons c r ih => rw [List.cons_append, bval_cons, bval_cons, ih, List.length_cons, pow_succ]; ring

theorem bitsToNat_foldl (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) acc = bval bs.reverse + acc * 2 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp [bval]
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, bval_append_single, List.length_reverse,
      List.length_cons, pow_succ]
    cases b <;> simp <;> ring

theorem polyT_bitsToNat : PolyT bitsToNat := by
  refine PolyT.congr (f := fun bs => bval bs.reverse) (by fun_prop) (fun bs => ?_)
  unfold bitsToNat; rw [bitsToNat_foldl]; simp

/-- Splitting into blocks of `m`, without arrays. -/
def chunkL {α : Type} (m : ℕ) (l : List α) : List (List α) :=
  (List.range ((l.length + m - 1) / m)).map fun i => (l.drop (i * m)).take m

theorem chunkL_single {α : Type} (m : ℕ) (a : List α) (h1 : 1 ≤ a.length) (h2 : a.length ≤ m) :
    chunkL m a = [a] := by
  unfold chunkL
  have : (a.length + m - 1) / m = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [this]; simp [List.take_of_length_le h2]

theorem chunkL_cons {α : Type} (m : ℕ) (a r : List α) (ha : a.length = m) (hm : 0 < m) :
    chunkL m (a ++ r) = a :: chunkL m r := by
  unfold chunkL
  have hk : (a.length + r.length + m - 1) / m = (r.length + m - 1) / m + 1 := by
    rw [ha]
    have : m + r.length + m - 1 = (r.length + m - 1) + m * 1 := by omega
    rw [this, Nat.add_mul_div_left _ _ hm]
  rw [List.length_append, hk, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [← ha]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← ha, List.drop_left]

theorem go_eq {α : Type} (m : ℕ) (hm : 0 < m) : ∀ (xs : List α) (a : Array α) (b : Array (List α)),
    1 ≤ a.size → a.size ≤ m →
    List.toChunks.go m xs a b = b.toList ++ chunkL m (a.toList ++ xs) := by
  intro xs
  induction xs with
  | nil =>
    intro a b h1 h2
    simp only [List.toChunks.go, Array.toList_push, List.append_nil]
    rw [chunkL_single m a.toList (by simpa using h1) (by simpa using h2)]
  | cons x xs ih =>
    intro a b h1 h2
    simp only [List.toChunks.go]
    split
    · next h =>
      have hs : a.size = m := by simpa using h
      rw [ih _ _ (by simp) (by simp; omega)]
      have : a.toList ++ x :: xs = a.toList ++ ([x] ++ xs) := rfl
      rw [this, chunkL_cons m a.toList _ (by simpa using hs) hm]
      simp
    · next h =>
      have hne : a.size ≠ m := by simpa using h
      have hlt : a.size < m := by omega
      rw [ih _ _ (by simp) (by simpa using hlt)]
      simp

theorem toChunks_eq {α : Type} (m : ℕ) (hm : 0 < m) (l : List α) : l.toChunks m = chunkL m l := by
  cases l with
  | nil =>
    simp [List.toChunks, chunkL, hm]
  | cons x xs =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    show List.toChunks.go (k + 1) xs #[x] #[] = _
    rw [go_eq (k + 1) hm xs #[x] #[] (by simp) (by simp)]
    simp

theorem chunk_count_le (n m : ℕ) : (n + m - 1) / m ≤ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  apply Nat.div_le_of_le_mul
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have : 0 ≤ a * b := Nat.zero_le _
  ring_nf; omega

@[fun_prop] theorem polyT_chunkL {α β : Type} [Enc α] [Enc β] {m : α → ℕ} {l : α → List β} (hm : PolyT m)
    (hl : PolyT l) : PolyT (fun x => chunkL (m x) (l x)) := by
  unfold chunkL
  have hk : Unary (fun x => ((l x).length + m x - 1) / m x) :=
    Unary.of_le (Unary.of_length hl) (by fun_prop) (fun x => chunk_count_le _ _)
  exact PolyT.map (f := fun x i => ((l x).drop (i * m x)).take (m x)) (by fun_prop) (PolyT.range hk)

@[fun_prop] theorem polyT_bitsToNat' {α : Type} [Enc α] {f : α → List Bool} (hf : PolyT f) :
    PolyT (fun x => bitsToNat (f x)) := PolyT.comp polyT_bitsToNat hf

@[fun_prop] theorem polyT_readUnary' {α : Type} [Enc α] {f : α → List Bool} (hf : PolyT f) :
    PolyT (fun x => readUnary (f x)) := PolyT.comp polyT_readUnary hf

/-- The decoder's body after the header. -/
def decBody (p : ℕ × List Bool) : Option (List (List Lit)) :=
  if p.2 ≠ [] ∧ ((chunkL (p.1 + 1) p.2).all fun c => c.length == p.1 + 1) = true ∧
      (chunkL (p.1 + 1) p.2).length % 3 = 0 then
    some (chunkL 3 ((chunkL (p.1 + 1) p.2).map fun c => (c.headD false, bitsToNat c.tail)))
  else if p.2 = [] then some [] else none

theorem decode_eq (x : List Bool) : decode3CNF x = (readUnary x).bind decBody := by
  unfold decode3CNF
  rcases readUnary x with _ | ⟨w, rest⟩
  · rfl
  · dsimp only [bind, Option.bind]
    simp only [decBody, toChunks_eq _ (Nat.succ_pos w), toChunks_eq 3 (by norm_num : 0 < 3)]

theorem polyT_decBody : PolyT decBody := by
  unfold decBody
  fun_prop

theorem polyT_decode : PolyT decode3CNF := by
  refine PolyT.congr (f := fun x => (readUnary x).bind decBody) ?_ (fun x => (decode_eq x).symm)
  exact PolyT.optionBind (f := fun _ p => decBody p) (PolyT.comp polyT_decBody PolyT.id'.snd) (by fun_prop)

/-! ## Lexicographic comparison of number lists -/

/-- `a < b` lexicographically: compare at the first position where they differ, else by length. -/
def lexLt (a b : List ℕ) : Bool :=
  match (a.zip b).find? (fun p => p.1 != p.2) with
  | some p => decide (p.1 < p.2)
  | none => decide (a.length < b.length)

theorem lexLt_eq : ∀ a b : List ℕ, lexLt a b = decide (a < b)
  | [], [] => by simp [lexLt]
  | [], _ :: _ => by simp [lexLt]
  | _ :: _, [] => by simp [lexLt]
  | x :: a, y :: b => by
    have ih := lexLt_eq a b
    by_cases h : x = y
    · subst h
      have e : decide (x :: a < x :: b) = decide (a < b) := by simp [List.cons_lt_cons_iff]
      rw [e, ← ih]
      unfold lexLt
      simp only [List.zip_cons_cons, List.find?_cons, bne_self_eq_false, List.length_cons]
      generalize (a.zip b).find? (fun p => p.1 != p.2) = o
      cases o <;> simp
    · unfold lexLt
      simp [h, List.cons_lt_cons_iff]

@[fun_prop] theorem polyT_lexLt {α : Type} [Enc α] {a b : α → List ℕ} (ha : PolyT a) (hb : PolyT b) :
    PolyT (fun x => lexLt (a x) (b x)) := by
  have e : ∀ x, ((((a x).zip (b x)).find? (fun p => p.1 != p.2)).elim (decide ((a x).length < (b x).length))
      (fun p => decide (p.1 < p.2))) = lexLt (a x) (b x) := by
    intro x; unfold lexLt; cases ((a x).zip (b x)).find? (fun p => p.1 != p.2) <;> rfl
  refine PolyT.congr ?_ e
  fun_prop

/-! ## Sorting without duplicates, by rank -/

/-- The `k`-th element is the one with exactly `k` smaller distinct elements. -/
def rankSort {β : Type} [DecidableEq β] (lt : β → β → Bool) (d : β) (l : List β) : List β :=
  (List.range l.dedup.length).map fun k =>
    (l.dedup.find? fun e => l.dedup.countP (fun y => lt y e) == k).getD d

theorem countP_lt_sorted {β : Type} [LinearOrder β] : ∀ (S : List β), S.Pairwise (· < ·) →
    ∀ (j : ℕ) (hj : j < S.length), S.countP (fun y => decide (y < S[j])) = j
  | [], _, j, hj => by simp at hj
  | a :: S, hS, 0, _ => by
    rw [List.pairwise_cons] at hS
    simp only [List.getElem_cons_zero, List.countP_cons, lt_self_iff_false, decide_false]
    rw [List.countP_eq_zero.2]
    · rfl
    · intro y hy; simp [le_of_lt (hS.1 y hy)]
  | a :: S, hS, j + 1, hj => by
    rw [List.pairwise_cons] at hS
    simp only [List.getElem_cons_succ, List.countP_cons]
    have hj' : j < S.length := by simpa using hj
    rw [countP_lt_sorted S hS.2 j hj']
    simp [hS.1 _ (List.getElem_mem hj')]

theorem rankSort_eq {β : Type} [LinearOrder β] (lt : β → β → Bool) (hlt : ∀ y e, lt y e = decide (y < e))
    (d : β) (l : List β) : rankSort lt d l = (l.toFinset).sort (· ≤ ·) := by
  set S := (l.toFinset).sort (· ≤ ·) with hSdef
  have hS : S.Pairwise (· < ·) :=
    (List.Pairwise.and (Finset.pairwise_sort (l.toFinset) (· ≤ ·)) (Finset.sort_nodup _ _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hmem : ∀ x, x ∈ l.dedup ↔ x ∈ S := by intro x; simp [S]
  have hperm : l.dedup.Perm S := (List.perm_ext_iff_of_nodup (List.nodup_dedup l) (Finset.sort_nodup _ _)).2 hmem
  have hlen : l.dedup.length = S.length := hperm.length_eq
  have hcount : ∀ e, l.dedup.countP (fun y => lt y e) = S.countP (fun y => decide (y < e)) := by
    intro e; simp only [hlt]; exact hperm.countP_eq _
  unfold rankSort
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hk : k < S.length := by simpa using h2
    have key : (l.dedup.find? fun e => l.dedup.countP (fun y => lt y e) == k) = some S[k] := by
      have hp : ∀ e ∈ l.dedup, (l.dedup.countP (fun y => lt y e) == k) = true ↔ e = S[k] := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem e).1 he)
        rw [hcount, countP_lt_sorted S hS j hj, beq_iff_eq]
        constructor
        · rintro rfl; rfl
        · intro h; exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).1 h
      rcases h : l.dedup.find? (fun e => l.dedup.countP (fun y => lt y e) == k) with _ | e
      · exfalso
        rw [List.find?_eq_none] at h
        have hm : S[k] ∈ l.dedup := (hmem _).2 (List.getElem_mem hk)
        exact h _ hm ((hp _ hm).2 rfl)
      · have he := List.mem_of_find?_eq_some h
        have hpe := List.find?_some h
        rw [(hp e he).1 hpe]
    rw [key]; rfl

theorem polyT_rankSort {α β : Type} [Enc α] [Enc β] [DecidableEq β] [EqT β] {lt : β → β → Bool}
    (hlt : PolyT fun p : β × β => lt p.1 p.2) (d : β) {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => rankSort lt d (l x)) := by
  unfold rankSort
  have hlt' : ∀ {γ : Type} [Enc γ] {a b : γ → β}, PolyT a → PolyT b → PolyT (fun z => lt (a z) (b z)) :=
    fun ha hb => PolyT.comp hlt (PolyT.prodMk ha hb)
  have hD : PolyT fun x => (l x).dedup := by fun_prop
  have hk : Unary fun x => (l x).dedup.length := Unary.of_length hD
  refine PolyT.map (f := fun x k => ((l x).dedup.find? fun e => (l x).dedup.countP (fun y => lt y e) == k).getD d)
    ?_ (PolyT.range hk)
  refine PolyT.optionGetD ?_ (PolyT.const d)
  refine PolyT.find? (f := fun (p : α × ℕ) (e : β) => (l p.1).dedup.countP (fun y => lt y e) == p.2)
    ?_ (by fun_prop)
  refine PolyT.beq' ?_ (by fun_prop)
  exact PolyT.countP (f := fun (q : (α × ℕ) × β) (y : β) => lt y q.2) (hlt' (by fun_prop) (by fun_prop))
    (by fun_prop)

/-! ## OpenAI's output format as list operations -/

open OAI.Algorithms.SubexponentialSAT.Encoding

theorem frame_eq (bs : List Bool) : frame bs = bs.flatMap (fun b => [true, b]) ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [frame, List.foldr_cons] at ih ⊢; rw [ih]; simp

theorem encodeList_eq {γ : Type} (enc : γ → List Bool) (xs : List γ) :
    encodeList enc xs = xs.flatMap (fun a => true :: frame (enc a)) ++ [false] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [encodeList, ih, List.flatMap_cons, List.cons_append, List.append_assoc]

/-- A unary number capped by a unary bound (the cap never bites on valid codes). -/
def capNat (n : ℕ) (q : ℕ) : List Bool := (List.replicate (min q n) ()).map (fun _ => true) ++ [false]

theorem capNat_eq (n q : ℕ) (h : q ≤ n) : capNat n q = encodeNat q := by
  simp [capNat, encodeNat, Nat.min_eq_left h, List.map_replicate]

@[fun_prop] theorem polyT_capNat {α : Type} [Enc α] {L : α → List Bool} {q : α → ℕ} (hL : PolyT L) (hq : PolyT q) :
    PolyT (fun x => capNat (3 * (L x).length + 1) (q x)) := by
  unfold capNat
  have hU : Unary fun x => min (q x) (3 * (L x).length + 1) :=
    Unary.of_le ((Unary.const 3).mul (Unary.of_length hL) |>.add (Unary.const 1)) (by fun_prop)
      (fun x => Nat.min_le_right _ _)
  have hR : PolyT fun x => List.replicate (min (q x) (3 * (L x).length + 1)) () := hU
  exact PolyT.append (PolyT.map (f := fun _ _ => true) (PolyT.const true) hR) (PolyT.const _)

/-! ## The re-encoder as list operations -/

def ltN (a b : ℕ) : Bool := decide (a < b)

def fr (bs : List Bool) : List Bool := bs.flatMap (fun b => [true, b]) ++ [false]

/-- Occurring variables, sorted. -/
def vsOf (F : List (List Lit)) : List ℕ := rankSort ltN 0 (F.flatten.map Prod.snd)

/-- Sorted literal codes of one clause. -/
def codesOf (vs : List ℕ) (C : List Lit) : List ℕ :=
  rankSort ltN 0 (C.map fun l => 2 * vs.idxOf l.2 + if l.1 then 1 else 0)

/-- The body for a decoded formula; `x` only supplies the unary cap. -/
def body (x : List Bool) (F : List (List Lit)) : List Bool :=
  capNat (3 * x.length + 1) (vsOf F).length ++
    ((rankSort lexLt [] (F.map (codesOf (vsOf F)))).flatMap (fun a =>
      true :: fr ((a.flatMap fun q => true :: fr (capNat (3 * x.length + 1) q)) ++ [false]))) ++ [false]

/-- The re-encoder, list version. `badEnc` is the encoding of the fixed unsatisfiable formula. -/
def renc (badEnc : List Bool) (x : List Bool) : List Bool := (decode3CNF x).elim badEnc (body x)

@[fun_prop] theorem polyT_ltN {α : Type} [Enc α] {a b : α → ℕ} (ha : PolyT a) (hb : PolyT b) :
    PolyT (fun x => ltN (a x) (b x)) := by unfold ltN; fun_prop

@[fun_prop] theorem polyT_fr {α : Type} [Enc α] {a : α → List Bool} (ha : PolyT a) :
    PolyT (fun x => fr (a x)) := by unfold fr; fun_prop

@[fun_prop] theorem polyT_vsOf {α : Type} [Enc α] {F : α → List (List Lit)} (hF : PolyT F) :
    PolyT (fun x => vsOf (F x)) := by
  unfold vsOf
  exact polyT_rankSort (by fun_prop) 0 (by fun_prop)

@[fun_prop] theorem polyT_codesOf {α : Type} [Enc α] {vs : α → List ℕ} {C : α → List Lit} (hv : PolyT vs)
    (hC : PolyT C) : PolyT (fun x => codesOf (vs x) (C x)) := by
  unfold codesOf
  exact polyT_rankSort (by fun_prop) 0 (by fun_prop)

theorem polyT_body : PolyT (fun p : List Bool × List (List Lit) => body p.1 p.2) := by
  unfold body
  have hS : PolyT fun p : List Bool × List (List Lit) => rankSort lexLt [] (p.2.map (codesOf (vsOf p.2))) :=
    polyT_rankSort (by fun_prop) [] (by fun_prop)
  fun_prop

theorem polyT_renc (badEnc : List Bool) : PolyT (renc badEnc) := by
  unfold renc
  exact PolyT.optionElim polyT_decode (PolyT.const badEnc) polyT_body

end WeakETHBridge.Poly

/-! # Stage C2c: the re-encoder in polynomial time (via Anthropic's `Groundwork` toolkit) -/

namespace WeakETHBridge.C2c

open Groundwork OMA.S_weak_exponential_time_hypothesis

/-- The re-encoding as a stepped computation: all the work in `init`, no steps. -/
def M (hp : PolyT ReEnc.reenc) : Stepped (List Bool) (List Bool) where
  σ := List Bool
  init := ReEnc.reenc
  step := id
  out := some

instance (hp : PolyT ReEnc.reenc) : IsPolyT (M hp) where
  enc := inferInstanceAs (Enc (List Bool))
  carried := inferInstanceAs (Carried (List Bool))
  init := hp
  step := by show PolyT (fun x : List Bool => x); fun_prop
  out := by show PolyT (fun x : List Bool => some x); fun_prop

theorem size_list_bool (l : List Bool) : HasSize.size l = 2 * l.length + 1 := by
  show (l.map fun x => HasSize.size x + 1).sum + 1 = _
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have : HasSize.size b = 1 := rfl
    omega

theorem reenc_len_le (x : List Bool) : (ReEnc.reenc x).length ≤ (x.length + 1) ^ 3 + 6 := by
  by_cases hx : x = []
  · subst hx; rw [ReEnc.reenc_nil, ReEnc.bad_length]; omega
  · have := ReEnc.reenc_length x hx; omega

/-- If `reenc` is `PolyT`, the re-encoder hypothesis holds. -/
theorem reencoder_of_polyT (hp : PolyT ReEnc.reenc) : ReencoderHypothesis := by
  obtain ⟨N, q, -, hN⟩ := CountKSat.exists_tmW (M hp)
  let B : ℕ → ℕ := fun n => q * (n + (2 * ((n + 1) ^ 3 + 6) + 1) + 1) ^ q
  have run : ∀ x : List Bool, Nonempty (Turing.TM2OutputsInTime N.tm (List.map N.inputAlphabet.invFun x)
      (some (List.map N.outputAlphabet.invFun (ReEnc.reenc x))) (B x.length)) := by
    intro x
    have hr : (M hp).Runs x 0 (HasSize.size (ReEnc.reenc x)) (ReEnc.reenc x) :=
      Stepped.Reaches.halt rfl le_rfl
    obtain ⟨o⟩ := hN x 0 _ _ hr
    refine Compose.outputsInTime_mono o ?_
    have hs : HasSize.size (ReEnc.reenc x) ≤ 2 * ((x.length + 1) ^ 3 + 6) + 1 := by
      rw [size_list_bool]; have := reenc_len_le x; omega
    simp only [B, zero_add, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨⟨⟨N.tm, N.inputAlphabet, N.outputAlphabet⟩, B, fun x => Classical.choice (run x)⟩,
    q * 16 ^ q, 3 * q, fun n => ?_⟩
  show q * (n + (2 * ((n + 1) ^ 3 + 6) + 1) + 1) ^ q ≤ q * 16 ^ q * (n + 1) ^ (3 * q)
  have h1 : n + (2 * ((n + 1) ^ 3 + 6) + 1) + 1 ≤ 16 * (n + 1) ^ 3 := by
    have : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  calc q * (n + (2 * ((n + 1) ^ 3 + 6) + 1) + 1) ^ q ≤ q * (16 * (n + 1) ^ 3) ^ q :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = q * 16 ^ q * (n + 1) ^ (3 * q) := by rw [mul_pow, ← pow_mul]; ring

end WeakETHBridge.C2c

#print axioms WeakETHBridge.C2c.reencoder_of_polyT

/-! ## The list re-encoder equals `reenc` -/

namespace WeakETHBridge.C2c

open OMA.S_weak_exponential_time_hypothesis OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Encoding WeakETHBridge.Poly Groundwork

theorem vsOf_eq (F : List (List Lit)) : vsOf F = ReEnc.vars F :=
  rankSort_eq ltN (fun _ _ => rfl) 0 _

theorem codesOf_eq (F : List (List Lit)) (C : List Lit) (hC : C ∈ F) :
    codesOf (ReEnc.vars F) C = clauseNumbers (ReEnc.clause F C hC) := by
  unfold codesOf clauseNumbers ReEnc.clause
  rw [rankSort_eq ltN (fun _ _ => rfl) 0]
  congr 1
  ext q
  simp [literalCode, ReEnc.ren]
  constructor
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨_, Or.inl ⟨b, hb, rfl⟩, by simp⟩
    · exact ⟨_, Or.inr ⟨b, hb, rfl⟩, by simp⟩
  · rintro ⟨a, (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩), rfl⟩
    · left; exact ⟨b, hb, by simp⟩
    · right; exact ⟨b, hb, by simp⟩

theorem cs_eq (F : List (List Lit)) :
    rankSort lexLt [] (F.map (codesOf (vsOf F))) = cnfNumbers (ReEnc.cnf F) := by
  have h1 : rankSort lexLt [] (F.map (codesOf (vsOf F))) =
      ((F.map (codesOf (vsOf F))).toFinset).sort (· ≤ ·) := by
    convert rankSort_eq lexLt (fun a b => (lexLt_eq a b).trans (decide_eq_decide.mpr Iff.rfl)) []
      (F.map (codesOf (vsOf F)))
  rw [h1, vsOf_eq]
  unfold cnfNumbers ReEnc.cnf
  congr 1
  ext D
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨_, ⟨C, hC, rfl⟩, (codesOf_eq F C hC).symm⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, codesOf_eq F C hC⟩


theorem code_lt {v : ℕ} (G : SAT.CNF (Fin v)) (a : List ℕ) (ha : a ∈ cnfNumbers G) (q : ℕ) (hq : q ∈ a) :
    q < 2 * v := by
  unfold cnfNumbers at ha
  rw [Finset.mem_sort, Finset.mem_image] at ha
  obtain ⟨D, -, rfl⟩ := ha
  unfold clauseNumbers at hq
  rw [Finset.mem_sort, Finset.mem_image] at hq
  obtain ⟨l, -, rfl⟩ := hq
  have := l.variable.isLt
  unfold literalCode; split <;> omega

theorem renc_eq (x : List Bool) : renc (encodeCNF ReEnc.bad) x = ReEnc.reenc x := by
  unfold renc ReEnc.reenc ReEnc.out
  rcases h : decode3CNF x with _ | F
  · rfl
  · simp only [Option.elim]
    unfold body
    have hv : (ReEnc.vars F).length ≤ x.length := by
      have := (ReEnc.decode_facts h).2; have := ReEnc.vars_length_le F; omega
    rw [cs_eq, vsOf_eq, capNat_eq _ _ (by omega), encodeCNF, encodeCNFBody, encodeList_eq,
      List.append_assoc]
    congr 2
    apply List.flatMap_congr
    intro a ha
    rw [fr, frame_eq, encodeList_eq]
    congr 3
    apply congrArg (· ++ [false])
    apply List.flatMap_congr
    intro q hq
    rw [fr, frame_eq, capNat_eq _ _ (by have := code_lt _ a ha q hq; omega)]

/-- **Stage C2c.** The re-encoder runs in polynomial time on Mathlib's `TM2`. -/
theorem polyT_reenc : PolyT ReEnc.reenc :=
  (polyT_renc (encodeCNF ReEnc.bad)).congr renc_eq

theorem reencoderHypothesis : ReencoderHypothesis := reencoder_of_polyT polyT_reenc

/-- **The bridge, unconditional**: the site's Weak ETH implies OpenAI's `WeakETH`. -/
theorem siteWeakETH_implies_openAI_WeakETH_unconditional :
    OMA.S_weak_exponential_time_hypothesis.SiteWeakETH → OAI.Computability.MultitapeWeakETH.WeakETH :=
  siteWeakETH_implies_openAI_WeakETH'' reencoderHypothesis


end WeakETHBridge.C2c

#print axioms WeakETHBridge.C2c.siteWeakETH_implies_openAI_WeakETH_unconditional

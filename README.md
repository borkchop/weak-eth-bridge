# Weak ETH bridge (Stages A, B and C1)

A Lean 4 / Mathlib proof that the Weak Exponential Time Hypothesis as stated for
[Left to Solve](https://lefttosolve.com) (Mathlib `TM2` machines, inputs as bitstrings, a
binary-index 3-CNF encoding) implies OpenAI's `WeakETH` (openai/math, family 379,
`OAI.Computability.MultitapeWeakETH.WeakETH`), **assuming one explicitly stated simulation hypothesis**.

## Main theorem

```lean
theorem WeakETHBridge.siteWeakETH_implies_openAI_WeakETH (hsim : SimulationHypothesis) :
    SiteWeakETH → WeakETH
```

`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound` (no `sorry`, no `native_decide`).

## What is proved, and what is assumed

- **Definitions are exact.** OpenAI's `WeakETH`, `PowerSavingDecision`, `FiniteMultiTapeMachine`,
  `MultiTapeHaltsIn` and `encodeCNF` are copied verbatim from openai/math@3344da5
  (`lean/ComparatorChallenges/MultitapeWeakETH.lean`). The site-side statement is the `main` of the
  Lean statement drafted for the Left to Solve Weak ETH proposal (PR #167973).
- **Assumed (`SimulationHypothesis`):** a deterministic multitape decider for OpenAI-encoded 3-SAT,
  running in time `T v ℓ` (monotone), yields a Mathlib `TM2` decider for the site's 3-SAT language
  running in time `a · (T L (L+1)^3 + L + 1)^e` on inputs of length `L`. This packages three
  standard facts: renaming a formula to its occurring variables (`v ≤ L`), re-encoding it in OpenAI's
  unary, sorted format (length `≤ (L+1)^3`, in polynomial time), and simulating multitape machines on
  stacks with constant overhead per step. None of these is formalized here.
- **Proved:** all of the asymptotics. A power-saving decider (time `2^{C v^{1-η}} · poly`) would give
  a `TM2` decider running in time `≤ K · 2^{L^{1-η/2}}` at **every** input length `L`, contradicting the
  site statement at `ε = η/2`.

Consequently, results that OpenAI proves from `WeakETH` (for example the `Ω(n √log n)` lower bound for
multitape integer multiplication) hold under the site's statement plus `SimulationHypothesis`.

## Stage B: the multitape simulation is proved

```lean
theorem WeakETHBridge.Sim.simulate (M : FiniteMultiTapeMachine) (input : List Bool) (b : Bool) (t : ℕ)
    (h : MultiTapeHaltsIn M input b t) :
    Nonempty (TM2OutputsInTime (Sim.tm M) input (some [b])
      ((2 * Fintype.card M.K + 4) * (t + input.length + 1)))

theorem WeakETHBridge.simulationHypothesis_of_encoding :
    EncodingHypothesis → SimulationHypothesis

theorem WeakETHBridge.siteWeakETH_implies_openAI_WeakETH' (henc : EncodingHypothesis) :
    SiteWeakETH → WeakETH
```

All three report only `propext`, `Classical.choice`, `Quot.sound`.

`Sim.tm M` is an explicit Mathlib `FinTM2` that simulates any OpenAI `FiniteMultiTapeMachine` `M`. Each
tape `k` is a pair of stacks: the reversed left part, and the head cell followed by the right part.
The machine has four labels:
- copy the input onto the input tape's left stack (reversed);
- move it to the right stack;
- simulate: read every head, then write and move every tape, all in **one** `TM2` step per multitape step;
- clear all stacks and output the answer bit.

The bound is linear: `(2|K| + 4)(t + n + 1)` steps for a run of `t` multitape steps on input length `n`.

So the remaining assumption is now `EncodingHypothesis`. It says that composing `Sim.tm M` with a
polynomial-time re-encoding (site encoding → OpenAI's unary, sorted `encodeCNF`) gives a `TM2` decider
for the site's language. That is Stage C (the transducer, plus `TM2` composition).

## Stage C1: composing `TM2` machines

```lean
theorem WeakETHBridge.Compose.compose (f : A.Γ A.k₁ → B.Γ B.k₀) ...
    (hA : TM2OutputsInTime A l (some l') m₁) (hB : TM2OutputsInTime B (l'.map f) (some l'') m₂) :
    Nonempty (TM2OutputsInTime (Compose.tm A B f) l (some l'') (m₂ + (2 * l'.length + 2) + m₁))

theorem WeakETHBridge.Compose.computable_comp
    (h₁ : TM2ComputableInTime ea eb f₁) (h₂ : TM2ComputableInTime eb ec f₂) ... (len : ℕ → ℕ)
    (hlen : ∀ a, (eb (f₁ a)).length ≤ len (ea a).length) (hmono : Monotone h₂.time) :
    ∃ h : TM2ComputableInTime ea ec (f₂ ∘ f₁),
      ∀ n, h.time n = h₂.time (len n) + (2 * len n + 2) + h₁.time n
```

Both report only `propext`, `Classical.choice`, `Quot.sound`. `Compose.tm A B f` is a general `FinTM2`
construction, independent of Weak ETH:
- its stacks are `A`'s, `B`'s, and one temporary stack;
- `A`'s program runs with `halt` replaced by a jump to a transfer routine;
- the transfer moves `A`'s output through the temporary stack onto `B`'s input stack, in order;
- then `B`'s program runs.

## Roadmap

- Stage C2: the re-encoding transducer (site encoding → OpenAI's `encodeCNF` of the renamed formula) as a
  polynomial-time `TM2` machine. Together with C1 and Stage B, this discharges `EncodingHypothesis`.
  The output-length bound needed here was proved by sturdy4days (PR #167973 discussion).

## Building

Lean `v4.33.1`, Mathlib `v4.33.1` (the pin used by Left to Solve).

```
lake exe cache get
lake build
```

## Credits

The mathematics and Lean definitions of `WeakETH` and the multitape model are OpenAI's (Apache-2.0).
The hypothesis's name and its equivalence to the Stearns–Hunt Satisfiability Hypothesis are due to
the MIT Hardness Group (arXiv:2611.02650). This bridge was written with AI assistance
(Claude Code), with research support from Grok.

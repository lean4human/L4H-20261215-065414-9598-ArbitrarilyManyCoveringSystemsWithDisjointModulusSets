import CoverSieve.SieveRecursion2
import CoverSieve.FiniteLcm2
import CoverSieve.ResidueLift2
import CoverSieve.FiniteIndexAdapter2

/- Adapted from https://github.com/linrock/math-proofs/tree/7caa4144741e10f96cf79d6f7313a0efd9a18b67/erdos-2/Proofs/NoncoverageCapstone2.lean

MIT License

Copyright (c) 2026 Linmiao Xu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- The finite noncoverage theorem for the sieve. -/

open scoped BigOperators

namespace Erdos2.Noncoverage

/-- The smooth and late budgets use constants independent of every finite
modulus set and its arbitrary signed residue function. -/
theorem finiteSetNoncoveringBound : FiniteIndex.FiniteSetNoncoveringBound := by
  classical
  obtain ⟨C, hC, A, _hA, M, _hM, hprod, hlate, hinitial⟩ :=
    Analytic.uniform_budget_selection
  refine ⟨M, ?_⟩
  intro D hD r
  have hDpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    exact lt_of_le_of_lt (Nat.zero_le M) (hD d hd)
  obtain ⟨N, hN, hdiv⟩ := FiniteLcm.exists_positive_common_multiple D hDpos
  have _ : NeZero N := ⟨hN.ne'⟩
  have hprod' : ∀ p : ℕ, 2 ≤ p → ∀ s : Finset ℕ,
      (∀ q ∈ s, q.Prime ∧ q < p) →
        (∏ q ∈ s, EulerMoment.factorBound (q : ℝ)) ≤
          C * Real.log (p : ℝ) ^ 6 := by
    intro p hp s hs
    simpa only [EulerMoment.factorBound, Analytic.deltaHalfFactor] using
      hprod p hp s hs
  obtain ⟨w, _hw, hmass⟩ :=
    SieveRecursion.exists_sieve_weight N D r C A hC.le hprod'
  have hsmooth :
      (∑ d ∈ D.filter (fun d => ∀ q ∈ d.primeFactors, q ≤ A),
        1 / (d : ℝ)) < (1 : ℝ) / 4 := by
    apply hinitial
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d hd
      exact (hD d (Finset.mem_filter.mp hd).1).le
  have htail :
      (∑ p ∈ N.primeFactors.filter (fun p => A < p),
        Analytic.latePrimeCost C p) < (1 : ℝ) / 4 := by
    apply hlate
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hhalf :
      FiniteWeight.mass w.value (CoveringModel.coveredSet D r N) <
        (1 : ℝ) / 2 := by
    linarith
  obtain ⟨x, hx⟩ := FiniteWeight.exists_outside_of_mass_lt_one w.value
    (CoveringModel.coveredSet D r N) w.normalized
    (lt_trans hhalf (by norm_num))
  have havoid : ∀ d : {d : ℕ // d ∈ D},
      ZMod.castHom (hdiv d.val d.property) (ZMod d.val) x ≠
        (r d.val : ZMod d.val) := by
    intro d heq
    apply hx
    exact (CoveringModel.mem_coveredSet D r N x).mpr
      ⟨d.val, d.property, hdiv d.val d.property, heq⟩
  obtain ⟨z, hz⟩ := ResidueLift.integer_lift_of_avoiding_reductions
    (fun d : {d : ℕ // d ∈ D} => d.val)
    (fun d : {d : ℕ // d ∈ D} => r d.val)
    (fun d => hdiv d.val d.property) x havoid
  exact ⟨z, fun d hd => hz ⟨d, hd⟩⟩

end Erdos2.Noncoverage

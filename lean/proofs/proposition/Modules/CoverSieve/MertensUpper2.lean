import Mathlib
import CoverSieve.PrimeProduct

/- Adapted from https://github.com/linrock/math-proofs/tree/7caa4144741e10f96cf79d6f7313a0efd9a18b67/erdos-2/Proofs/MertensUpper2.lean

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

/- A logarithmic bound for finite Euler products. -/

open scoped BigOperators
open Filter Asymptotics Topology

namespace Erdos2.Analytic

noncomputable def inverseEuler (p : ℕ) : ℝ :=
  ∏ q ∈ (Finset.Ioc 0 p).filter Nat.Prime, ((q : ℝ) / ((q : ℝ) - 1))

theorem inverseEuler_uniform_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 2 ≤ p →
      inverseEuler p ≤ C * Real.log (p : ℝ) := by
  simpa only [inverseEuler] using CoverSieve.primeProduct_le_log

theorem finitePrimeProduct_uniform_log_bound (f : ℕ → ℝ)
    (hf : ∀ q : ℕ, Nat.Prime q →
      0 ≤ f q ∧ f q ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 2 ≤ p →
      ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q ∧ q < p) →
        (∏ q ∈ s, f q) ≤ C * Real.log (p : ℝ) ^ 6 := by
  obtain ⟨K, hK, hEuler⟩ := inverseEuler_uniform_log_bound
  refine ⟨K ^ 6, pow_pos hK _, ?_⟩
  intro p hp s hs
  let t : Finset ℕ := (Finset.Ioc 0 p).filter Nat.Prime
  have hst : s ⊆ t := by
    intro q hqs
    have h := hs q hqs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨h.1.pos, h.2.le⟩, h.1⟩
  have hq2 (q : ℕ) (hqt : q ∈ t) : (2 : ℝ) ≤ q := by
    exact_mod_cast (Finset.mem_filter.mp hqt).2.two_le
  have hqpos (q : ℕ) (hqt : q ∈ t) :
      0 ≤ (q : ℝ) / ((q : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg q) (by linarith [hq2 q hqt])
  have hsubset :
      (∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) ^ 6) ≤
      (∏ q ∈ t, ((q : ℝ) / ((q : ℝ) - 1)) ^ 6) := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀ hst
    · intro q hqs
      exact pow_nonneg (hqpos q (hst hqs)) _
    · intro q hqt _
      have hOne : 1 ≤ (q : ℝ) / ((q : ℝ) - 1) := by
        apply (le_div_iff₀ (by linarith [hq2 q hqt])).mpr
        linarith
      exact one_le_pow₀ hOne
  have hEulerNonneg : 0 ≤ inverseEuler p := by
    exact Finset.prod_nonneg fun q hqt => hqpos q hqt
  calc
    _ ≤ ∏ q ∈ s, (((q : ℝ) / ((q : ℝ) - 1)) ^ 6) :=
      Finset.prod_le_prod₀ (fun q hqs => (hf q (hs q hqs).1).1)
        (fun q hqs => (hf q (hs q hqs).1).2)
    _ ≤ ∏ q ∈ t, (((q : ℝ) / ((q : ℝ) - 1)) ^ 6) := hsubset
    _ = inverseEuler p ^ 6 := by rw [Finset.prod_pow]; rfl
    _ ≤ (K * Real.log (p : ℝ)) ^ 6 :=
      pow_le_pow_left₀ hEulerNonneg (hEuler p hp) 6
    _ = _ := mul_pow _ _ _

theorem uniform_finite_tail_of_summable (f : ℕ → ℝ)
    (hf : Summable f) (hpos : ∀ n : ℕ, 0 ≤ f n)
    (ε : ℝ) (hε : 0 < ε) (B : ℕ) :
    ∃ A : ℕ, B ≤ A ∧ ∀ s : Finset ℕ,
      (∀ n ∈ s, A ≤ n) → (∑ n ∈ s, f n) < ε := by
  have hsmall : ∀ᶠ A : ℕ in atTop, (∑' n : ℕ, f (n + A)) < ε :=
    (tendsto_sum_nat_add f).eventually_lt_const hε
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hsmall
  let A : ℕ := max A₀ B
  refine ⟨A, le_max_right _ _, ?_⟩
  intro s hs
  have hinj : ∀ n ∈ s, ∀ m ∈ s, n - A = m - A → n = m := by
    intro n hn m hm hnm
    have hna := hs n hn
    have hma := hs m hm
    omega
  have heq : (∑ n ∈ s.image (fun n => n - A), f (n + A)) =
      (∑ n ∈ s, f n) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.sub_add_cancel (hs n hn)]
  have hshift : Summable (fun n : ℕ => f (n + A)) :=
    (summable_nat_add_iff A).mpr hf
  rw [← heq]
  exact lt_of_le_of_lt
    (hshift.sum_le_tsum _ (fun n _ => hpos (n + A)))
    (hA₀ A (le_max_left _ _))

end Erdos2.Analytic

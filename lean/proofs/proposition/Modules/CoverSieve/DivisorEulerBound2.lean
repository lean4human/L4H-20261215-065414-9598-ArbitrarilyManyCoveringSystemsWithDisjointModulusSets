import CoverSieve.NaturalDivisorModel2
import CoverSieve.EulerMoment2
import CoverSieve.AnalyticTail2

/- Adapted from https://github.com/linrock/math-proofs/tree/7caa4144741e10f96cf79d6f7313a0efd9a18b67/erdos-2/Proofs/DivisorEulerBound2.lean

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

/-!
# Euler-product bound for the divisor-pair LCM sum

Bounds the double divisor sum
$$\sum_{m \mid Q} \sum_{e \mid Q} \frac{2^{\omega(\operatorname{lcm}(m, e))}}{\operatorname{lcm}(m, e)}$$
by the product over primes $q \mid Q$ of $1 + 2(3q - 1)/(q - 1)^2$, and hence by
$\prod_{q \mid Q} (q / (q - 1))^6$.
-/

namespace Erdos2.DivisorEuler

open scoped BigOperators

theorem divisor_pair_sum_le_product (Q : ℕ) (hQ : Q ≠ 0) :
    (∑ m ∈ Q.divisors, ∑ e ∈ Q.divisors,
      (2 : ℝ) ^ (Nat.lcm m e).primeFactors.card / (Nat.lcm m e : ℝ)) ≤
      ∏ q ∈ Q.primeFactors, Erdos2.EulerMoment.factorBound (q : ℝ) := by
  classical
  calc
    _ = Erdos2.EulerMoment.doubleVectorSum
        (fun q : Erdos2.DivisorModel.PrimeIndex Q => (q : ℝ))
        (fun q => Q.factorization (q : ℕ)) := by
      rw [Erdos2.DivisorModel.double_divisor_sum_eq_vector Q hQ]
      simp only [Erdos2.EulerMoment.doubleVectorSum, Erdos2.EulerMoment.pairWeight]
      apply Finset.sum_congr
      · ext a
        simp
      · intro a ha
        apply Finset.sum_congr
        · ext b
          simp
        · intro b hb
          apply Finset.prod_congr
          · ext p
            simp
          · intro p hp
            rfl
    _ ≤ ∏ q : Erdos2.DivisorModel.PrimeIndex Q,
        Erdos2.EulerMoment.factorBound (q : ℝ) :=
      Erdos2.EulerMoment.doubleVectorSum_le _ _ (by
        intro q
        exact_mod_cast (Nat.prime_of_mem_primeFactors q.property).two_le)
    _ = ∏ q ∈ Q.primeFactors, Erdos2.EulerMoment.factorBound (q : ℝ) := by
      exact Finset.prod_coe_sort Q.primeFactors
        (fun q : ℕ => Erdos2.EulerMoment.factorBound (q : ℝ))

theorem divisor_pair_sum_le_inverseEuler_pow_six (Q : ℕ) (hQ : Q ≠ 0) :
    (∑ m ∈ Q.divisors, ∑ e ∈ Q.divisors,
      (2 : ℝ) ^ (Nat.lcm m e).primeFactors.card / (Nat.lcm m e : ℝ)) ≤
      (∏ q ∈ Q.primeFactors, (q : ℝ) / ((q : ℝ) - 1)) ^ 6 := by
  calc
    _ ≤ ∏ q ∈ Q.primeFactors, Erdos2.EulerMoment.factorBound (q : ℝ) :=
      divisor_pair_sum_le_product Q hQ
    _ ≤ _ := by
      simpa only [Erdos2.EulerMoment.factorBound] using
        Erdos2.Analytic.deltaHalfProduct_le_inverseEuler_pow_six
          Q.primeFactors Q.primeFactors (Finset.Subset.refl _)
          (fun q hq => Nat.prime_of_mem_primeFactors hq)

end Erdos2.DivisorEuler

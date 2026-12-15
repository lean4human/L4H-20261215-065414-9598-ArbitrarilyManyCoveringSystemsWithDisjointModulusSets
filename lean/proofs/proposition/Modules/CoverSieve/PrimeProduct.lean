import Mathlib

open Finset
open scoped ArithmeticFunction BigOperators

namespace CoverSieve

private theorem sum_prime_log_div (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ n.primesLE, Real.log (p : ℝ) / p) ≤ 2 * Real.log (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum :
      (∑ p ∈ n.primesLE, Real.log (p : ℝ) / p) * (n : ℝ) ≤
        2 * ∑ p ∈ n.primesLE, Real.log (p : ℝ) * (n / p : ℕ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hdiv : p ≤ n / p * p := by
      simpa using Nat.mul_le_mul_right p (Nat.div_pos hpn hprime.pos)
    have hnat : n ≤ 2 * (n / p * p) := by
      have := Nat.lt_div_mul_add (a := n) hprime.pos
      omega
    have hreal : (n : ℝ) / p ≤ 2 * (n / p : ℕ) := by
      apply (div_le_iff₀ hpR).mpr
      exact_mod_cast (show n ≤ 2 * (n / p) * p by simpa only [Nat.mul_assoc] using hnat)
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      Real.log (p : ℝ) / p * n = Real.log (p : ℝ) * (n / (p : ℝ)) := by ring
      _ ≤ Real.log (p : ℝ) * (2 * (n / p : ℕ)) := mul_le_mul_of_nonneg_left hreal hlog
      _ = _ := by ring
  have hsub : n.primesLE ⊆ Finset.Ioc 0 n := by
    intro p hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Ioc.mpr ⟨hprime.pos, hpn⟩
  have hprimeSum :
      (∑ p ∈ n.primesLE, Real.log (p : ℝ) * (n / p : ℕ)) ≤
        ∑ d ∈ Finset.Ioc 0 n, Λ d * (n / d : ℕ) := by
    calc
      _ = ∑ p ∈ n.primesLE, Λ p * (n / p : ℕ) := by
        exact Finset.sum_congr rfl fun p hp => by
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hlogSum :
      (∑ d ∈ Finset.Ioc 0 n, Λ d * (n / d : ℕ)) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ n, ArithmeticFunction.vonMangoldt_mul_zeta]
    calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 n, Real.log (n : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd' := Finset.mem_Ioc.mp hd
        exact Real.log_le_log (by exact_mod_cast hd'.1) (by exact_mod_cast hd'.2)
      _ = _ := by simp
  apply le_of_mul_le_mul_right _ hnR
  linarith

private theorem euler_factor_le (p : ℕ) (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    (p : ℝ) / (p - 1) ≤
      (1 - (p : ℝ) ^ (-1 - t))⁻¹ *
        Real.exp (2 * t * (Real.log (p : ℝ) / p)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hpSub : 0 < (p : ℝ) - 1 := by linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1.le
  have hden : 0 < 1 - (p : ℝ) ^ (-1 - t) := by
    rw [sub_pos]
    calc
      _ < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have heq : (p : ℝ) ^ (-1 - t) = (p : ℝ)⁻¹ * Real.exp (-(t * Real.log (p : ℝ))) := by
    rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    rw [show Real.log (p : ℝ) * -t = -(t * Real.log (p : ℝ)) by ring]
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  have hlocal : (1 - Real.exp (-(t * Real.log (p : ℝ)))) / (p - 1) ≤
      2 * t * (Real.log (p : ℝ) / p) := by
    calc
      _ ≤ (t * Real.log (p : ℝ)) / (p - 1) := by
        apply div_le_div_of_nonneg_right _ hpSub.le
        linarith [Real.add_one_le_exp (-(t * Real.log (p : ℝ)))]
      _ ≤ _ := by
        have hx : 0 ≤ t * Real.log (p : ℝ) := mul_nonneg ht.le hlog
        rw [show 2 * t * (Real.log (p : ℝ) / p) =
          (t * Real.log (p : ℝ)) / (p / 2) by ring]
        exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  calc
    _ = 1 + (1 - Real.exp (-(t * Real.log (p : ℝ)))) / (p - 1) := by
      rw [heq]
      field_simp
      ring
    _ ≤ _ := by linarith [Real.add_one_le_exp (2 * t * (Real.log (p : ℝ) / p))]

private theorem power_sum_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - t)) ≤ 1 + t⁻¹ := by
  have hneg : -1 - t < -1 := by linarith
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-1 - t)) (Set.Ici (1 : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by linarith)
  have hanti' : AntitoneOn (fun x : ℝ => x ^ (-1 - t)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_one] using hanti
  have hint := hanti'.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt hneg (by norm_num))
    (fun _ hx => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
  have htail : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-1 - t)) ≤ t⁻¹ := by
    change (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-1 - t)) ≤ t⁻¹
    refine hint.trans_eq ?_
    rw [Nat.cast_one, integral_Ioi_rpow_of_lt hneg (by norm_num)]
    rw [Real.one_rpow, show (-1 - t + 1) = -t by ring]
    simp [one_div]
  have hsum := (Real.summable_nat_rpow.mpr hneg).sum_add_tsum_nat_add 2
  rw [← hsum]
  have hzero : (0 : ℝ) ^ (-1 - t) = 0 := Real.zero_rpow (by linarith)
  simpa [Finset.sum_range_succ, hzero] using add_le_add_left htail (1 : ℝ)

private theorem tiltedEuler_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∏ p ∈ n.primesLE, (1 - (p : ℝ) ^ (-1 - t))⁻¹) ≤ 1 + t⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m : ℝ) ^ (-1 - t)
      map_one' := by simp
      map_mul' := fun x y => by
        push_cast
        exact Real.mul_rpow (by positivity) (by positivity) }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p : ℝ) ^ (-1 - t)‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have heuler := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hf (n + 1)).2.tsum_eq
  change (∑' m : (n + 1).smoothNumbers, (m.val : ℝ) ^ (-1 - t)) =
    ∏ p ∈ n.primesLE, (1 - (p : ℝ) ^ (-1 - t))⁻¹ at heuler
  rw [← heuler]
  exact ((Real.summable_nat_rpow.mpr (show -1 - t < -1 by linarith)).tsum_subtype_le
    _ _ (fun _ => by positivity)).trans (power_sum_le ht)

/-- A finite Euler product of reciprocal prime densities grows at most logarithmically. -/
theorem primeProduct_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, (p : ℝ) / (p - 1)) ≤ C * Real.log (n : ℝ) := by
  refine ⟨Real.exp 4 * ((Real.log 2)⁻¹ + 1), by positivity, ?_⟩
  intro n hn
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogn2 : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn := hlog2.trans_le hlogn2
  let t := (Real.log (n : ℝ))⁻¹
  have ht : 0 < t := inv_pos.mpr hlogn
  have hset : (Finset.Ioc 0 n).filter Nat.Prime = n.primesLE := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  rw [hset]
  have hsum : (∑ p ∈ n.primesLE, 2 * t * (Real.log (p : ℝ) / p)) ≤ 4 := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ 2 * t * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_prime_log_div n hn) (by positivity)
      _ = _ := by dsimp [t]; field_simp; norm_num
  have hinv : 1 ≤ (Real.log 2)⁻¹ * Real.log (n : ℝ) := by
    rw [← div_eq_inv_mul]
    exact (one_le_div hlog2).mpr hlogn2
  calc
    _ ≤ ∏ p ∈ n.primesLE, (1 - (p : ℝ) ^ (-1 - t))⁻¹ *
        Real.exp (2 * t * (Real.log (p : ℝ) / p)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        exact div_nonneg (by positivity) (by linarith)
      · intro p hp
        exact euler_factor_le p (Nat.mem_primesLE.mp hp).2 ht
    _ = (∏ p ∈ n.primesLE, (1 - (p : ℝ) ^ (-1 - t))⁻¹) *
        Real.exp (∑ p ∈ n.primesLE, 2 * t * (Real.log (p : ℝ) / p)) := by
      rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ ≤ (1 + t⁻¹) * Real.exp 4 :=
      mul_le_mul (tiltedEuler_le n ht) (Real.exp_le_exp.mpr hsum)
        (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := by
      dsimp [t]
      rw [inv_inv, mul_comm (1 + _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      linarith

end CoverSieve

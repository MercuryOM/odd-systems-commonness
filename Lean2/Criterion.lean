import Decay
noncomputable section
namespace F16
open Finset Filter Topology

variable {H I J : Type} [Fintype H] [Group H] [Fintype I] [Fintype J]

def SpectralSafe (k : ℕ) (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H) :=
  ∀ (X : Type) [Fintype X] (z : X → H → ℂ) (m : ℝ), |m| ≤ 1 → IsShift z →
    (∀ a, m^2 + ∑ x, ‖z x a‖^2 ≤ 1) →
    0 ≤ gap k r b m (fun i => moment (B i) z) (fun j => moment (A j) z)

def margin (k : ℕ) : ℝ := 1/(2*2^k)
def drift (k : ℕ) (M : ℝ) (n : ℕ) : ℝ := margin k * (n:ℝ) ^ (1-M)

theorem axes_negative (k : ℕ) (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H)
    (odd : ∀ j, Odd (B j).len) (i : I) (hi : 1 ≤ r i)
    (fail : ¬ Pass (translated A) (B i).count) (len : 3 ≤ size (B i).count) :
    ∃ (v : H → ℝ) (M : ℝ), 1 < M ∧ (∀ t, 1/2 < v t) ∧
      ∀ᶠ n : ℕ in atTop, |drift k M n| ≤ 1 ∧
        (∀ a, (drift k M n)^2 + ∑ x, ‖axis n v x a‖^2 ≤ 1) ∧
        gap k r b (drift k M n) (fun j => moment (B j) (axis n v))
          (fun j => moment (A j) (axis n v)) <
          -(margin k / 4) * ((n:ℝ) ^ (1-M))^2 := by
  obtain ⟨v,hv,hM,hgap⟩ := normalized fail len
  let M := price v (B i).count
  refine ⟨v,M,hM,hv,?_⟩
  have hm : 0 < margin k := by unfold margin; positivity
  have small : Tendsto (drift k M) atTop (𝓝 0) := by
    unfold drift
    simpa using (decay (show 1-M < 0 from sub_neg.mpr hM)).const_mul (margin k)
  have en := vanish (a := fun t => 1-2*v t) (fun t => by linarith [hv t])
  have hene : Tendsto (fun n => (drift k M n)^2 + ∑ t, (n:ℝ) ^ (1 - 2*v t)) atTop (𝓝 0) := by
    simpa using (small.pow 2).add en
  filter_upwards [eventually_gt_atTop 0,small.eventually (gt_mem_nhds zero_lt_one),
    hene.eventually (gt_mem_nhds zero_lt_one),
    (excess_zero b A v M hgap).eventually (gt_mem_nhds (show 0 < margin k/4 by positivity))]
    with n hn h1 he hex
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ drift k M n := mul_nonneg hm.le (Real.rpow_nonneg hn'.le _)
  have h1' : drift k M n ≤ 1 := le_of_lt h1
  refine ⟨by rwa [abs_of_nonneg hd],fun a => ?_,?_⟩
  · rw [axis_energy _ hn']
    exact le_of_lt he
  have hs := source_cost b A v M hn' hd h1'
  have ht := target_gain r B v i odd hi hn' hd
  have hr := (bias_cap hd h1' k).2.2
  have heq : (2:ℝ)^k * (margin k)^2 = margin k/2 := by
    unfold margin
    field_simp
  have hr' : E (drift k M n) k - 1 ≤ margin k/2 * ((n:ℝ)^(1-M))^2 := by
    apply hr.trans
    rw [drift,mul_pow,← mul_assoc,heq]
  have he' := mul_lt_mul_of_pos_right (show excess b A v M n < margin k/4 from hex)
    (sq_pos_of_pos (Real.rpow_pos_of_pos hn' (1-M)))
  change _ ≤ -(drift k M n * (n:ℝ) ^ (1-M)) at ht
  rw [drift] at ht
  unfold gap drift at *
  linarith only [hr',he',hs,ht]

theorem spectral_necessary (k : ℕ) (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H)
    (odd : ∀ j, Odd (B j).len) (hr : ∀ i, 1 ≤ r i)
    (len : ∀ i, 3 ≤ size (B i).count) (safe : SpectralSafe k r b A B) :
    ∀ i, Pass (translated A) (B i).count := by
  intro i
  by_contra fail
  obtain ⟨v,M,_,_,h⟩ := axes_negative k r b A B odd i (hr i) fail (len i)
  obtain ⟨n,hm,hen,hgap⟩ := h.exists
  have hpos := safe _ (axis n v) (drift k M n) hm (axis_shift n v) hen
  have hm' : 0 < margin k := by unfold margin; positivity
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity : 0 ≤ margin k/4)) (sq_nonneg _))) (hpos.trans_lt hgap)

theorem spectral_iff (k : ℕ) (odd : Odd k) (r : I → ℕ) (b : J → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ j, 1 ≤ b j) (tot : (∑ i, r i) + ∑ j, b j = k)
    (A : J → Table H) (B : I → Table H)
    (ha : ∀ j, size (A j).count = (k:ℝ) - b j)
    (ht : ∀ i, size (B i).count = (k:ℝ) - r i)
    (targetOdd : ∀ i, Odd (B i).len) (len : ∀ i, 3 ≤ size (B i).count)
    (paired : ∀ j, (A j).Paired) :
    SpectralSafe k r b A B ↔ ∀ i, Pass (translated A) (B i).count := by
  refine ⟨spectral_necessary k r b A B targetOdd hr len,?_⟩
  intro pass X inst z m hm hz he
  exact spectral_sufficient k odd r b hr hb tot A B ha ht paired pass z hz
    (fun a => (le_add_of_nonneg_left (sq_nonneg m)).trans (he a)) hm
end F16

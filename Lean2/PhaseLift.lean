import Natural
noncomputable section
namespace Two
open Finset F16
open scoped ComplexConjugate Classical
variable {p k d : ℕ} [Fact p.Prime]

def twist (x : (ZMod p)ˣ) : Twist (H p) where
  perm := Equiv.mulLeft (cls x)⁻¹
  swap b := decide (x * rep ((cls x)⁻¹ * b) ≠ rep b)
def angle (z : H p → ℂ) (u : (ZMod p)ˣ) :=
  if u = rep (cls u) then z (cls u) else conj (z (cls u))
def rad (p : ℕ) [Fact p.Prime] : ℝ := (2 * (Fintype.card (H p):ℝ))⁻¹
def phase (z : H p → ℂ) (u : (ZMod p)ˣ) := (rad p : ℂ) * angle z u

lemma rad_pos (p : ℕ) [Fact p.Prime] : 0 < rad p := by
  have h : 0 < (Fintype.card (H p):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold rad; positivity

lemma phase_conj (hp : 2 < p) (z : H p → ℂ) (u : (ZMod p)ˣ) :
    phase z (-u) = conj (phase z u) := by
  have hn : -rep (cls u) ≠ rep (cls u) := by
    intro he
    have eq := (signed_bij hp).1 (show signed (cls u,true) = signed (cls u,false) from he)
    cases eq
  simp only [phase,angle,cls_neg,map_mul,Complex.conj_ofReal]
  by_cases he : u = rep (cls u)
  · have hne : -u ≠ rep (cls u) := fun h => hn ((congrArg Neg.neg he).symm.trans h)
    rw [ite_eq_right hne,ite_eq_left he]
  · have hm : -u = rep (cls u) := by
      rcases sign_eq.mp (rep_cls (cls u)) with h|h
      · exact False.elim (he h.symm)
      exact h.symm
    rw [ite_eq_left hm,ite_eq_right he,starRingEnd_self_apply]

lemma phase_norm (z : H p → ℂ) (hz : ∀ a, ‖z a‖ = 1) (u : (ZMod p)ˣ) :
    ‖phase z u‖ = rad p := by
  rw [phase,norm_mul,Complex.norm_real,Real.norm_of_nonneg (rad_pos p).le]
  unfold angle
  split <;> simp [hz]

lemma phase_bounded (hp : 2 < p) (z : H p → ℂ) (hz : ∀ a, ‖z a‖ = 1) (y : ZMod p) :
    |(wave (phase z) y).re| ≤ 1 := by
  apply (wave_bound hp _ (fun _ => rad p) (phase_norm z hz) y).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,rad,mul_inv_cancel₀]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast Fintype.card_ne_zero)

lemma twist_term (x : (ZMod p)ˣ) (T : Table (H p)) (z : H p → ℂ) :
    term T (fun a => angle z (x * rep a)) = term ((twist x).apply T) z := by
  apply Fintype.prod_equiv (Equiv.mulLeft (cls x))
  intro a
  have e : cls (x * rep a) = cls x * a := by
    change cls x * cls (rep a) = _
    rw [rep_cls]
  simp only [angle,e,Equiv.coe_mulLeft,Twist.apply,twist,inv_mul_cancel_left]
  by_cases h : x * rep a = rep (cls x * a)
  · simp [h]
  · simp [h,mul_comm]

lemma phase_term (x : (ZMod p)ˣ) (T : Table (H p)) (z : H p → ℂ) :
    (term T (fun a => phase z (x * rep a))).re =
      rad p ^ T.len * (term ((twist x).apply T) z).re := by
  have e : term T (fun a => phase z (x * rep a)) =
      ((rad p ^ T.len : ℝ) : ℂ) * term ((twist x).apply T) z := by
    rw [← twist_term,Complex.ofReal_pow]
    unfold term Table.len Table.count
    rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
    apply prod_congr rfl
    intro a _
    simp only [phase,map_mul,Complex.conj_ofReal,mul_pow,pow_add]
    ring
  rw [e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
end Two

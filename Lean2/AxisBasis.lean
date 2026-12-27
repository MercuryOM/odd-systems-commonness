import RowSplit
noncomputable section
namespace Two
open Finset F16
open scoped ComplexConjugate
variable {p k d : ℕ} [Fact p.Prime]

abbrev Ax (p d : ℕ) := Fin d × (ZMod p)ˣ
def point (x : Ax p d) : V p d := fun j => if j = x.1 then x.2.val else 0
lemma point_ne (x : Ax p d) : point x ≠ 0 := by
  intro h
  have := congrFun h x.1
  simp [point] at this

lemma point_inj : Function.Injective (point (p:=p) (d:=d)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have h := congrFun he i
  by_cases e : i = j
  · subst j
    have : u = v := Units.ext (by simpa [point] using h)
    rw [this]
  simp [point,e] at h

def shift (x : Ax p d) (u : (ZMod p)ˣ) : Ax p d := (x.1,x.2 * u)
lemma point_shift (x : Ax p d) (u : (ZMod p)ˣ) :
    point (shift x u) = u.val • point x := by
  funext j
  simp [point,shift,mul_ite,mul_comm]

def axisFrame (p d : ℕ) [Fact p.Prime] : Frame p d (Ax p d) where
  e a := Option.elim a 0 point
  inj := by
    rintro (_|x) (_|y) h
    · rfl
    · exact False.elim (point_ne y h.symm)
    · exact False.elim (point_ne x h)
    exact congrArg some (point_inj h)
  zero := rfl
  pos x a := shift x (rep a)
  neg x a := shift x (-rep a)
  pos_eq x a := point_shift x _
  neg_eq x a := point_shift x _
  outside := by
    intro y hy b hb a he
    cases a with
    | none => exact smul_ne_zero hb y.property he.symm
    | some x =>
      apply hy (shift x (Units.mk0 b hb)⁻¹)
      change point x = _ at he
      change point (shift x _) = _
      rw [point_shift,he,smul_smul,Units.val_inv_eq_inv_val,Units.val_mk0,inv_mul_cancel₀ hb,one_smul]

lemma char_point (x : Ax p d) (y : V p d) :
    ch (point x) y = ZMod.stdAddChar (x.2.val * y x.1) := by
  unfold ch
  rw [prod_eq_single x.1]
  · simp [point]
  · intro j _ hj; simp [point,hj]
  simp

lemma cls_neg (a : (ZMod p)ˣ) : cls (-a) = cls a := sign_eq.mpr (Or.inr rfl)

def wave (c : (ZMod p)ˣ → ℂ) (y : ZMod p) := ∑ u, c u * ZMod.stdAddChar (u.val * y)

lemma wave_real (c : (ZMod p)ˣ → ℂ) (hc : ∀ u, c (-u) = conj (c u)) (y : ZMod p) :
    ((wave c y).re : ℂ) = wave c y := by
  have hn (a : ZMod p) : ZMod.stdAddChar (-a) = conj (ZMod.stdAddChar a) := by
    have hh : ‖ZMod.stdAddChar a‖ = 1 := by simp [ZMod.stdAddChar_apply]
    apply mul_left_cancel₀ (show ZMod.stdAddChar a ≠ 0 by rw [← norm_ne_zero_iff,hh]; norm_num)
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,Complex.mul_conj',hh]
    simp
  have hr : conj (wave c y) = wave c y := by
    unfold wave
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.neg _)
    intro u
    rw [Equiv.neg_apply,hc,Units.val_neg,neg_mul,hn,map_mul]
  exact (Complex.conj_eq_iff_re.mp hr)

lemma wave_center (c : (ZMod p)ˣ → ℂ) : avg (fun y => (wave c y).re) = 0 := by
  unfold avg
  rw [← Complex.re_sum]
  unfold wave
  rw [sum_comm]
  simp_rw [← mul_sum]
  have he (u : (ZMod p)ˣ) := scalar_zero u.val u.ne_zero
  simp_rw [he]
  simp

lemma wave_bound (hp : 2 < p) (c : (ZMod p)ˣ → ℂ) (w : H p → ℝ)
    (hc : ∀ u, ‖c u‖ = w (cls u)) (y : ZMod p) :
    |(wave c y).re| ≤ 2 * ∑ a, w a := by
  apply (Complex.abs_re_le_norm _).trans
  unfold wave
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one,hc]
  have he := Fintype.sum_bijective signed (signed_bij hp) (fun x => w (cls (signed x)))
    (fun u => w (cls u)) (fun _ => rfl)
  rw [← he,Fintype.sum_prod_type]
  simp [cls_signed,sum_add_distrib,two_mul]

lemma wave_recon (c : (ZMod p)ˣ → ℂ) (hc : ∀ u, c (-u) = conj (c u)) (y : V p d) :
    (totalY (fun a => (wave c a).re) y : ℂ) =
      ∑ x : Ax p d, c x.2 * ch (point x) y := by
  unfold totalY
  rw [Complex.ofReal_sum,Fintype.sum_prod_type]
  simp_rw [wave_real c hc,char_point]
  rfl
end Two

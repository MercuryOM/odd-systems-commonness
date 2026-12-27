import RowSplit
noncomputable section
namespace Two
open Finset F16
open scoped ComplexConjugate
variable {p k d : ℕ} [Fact p.Prime]

def op (a : Option (Nonzero p d)) : V p d := Option.elim a 0 Subtype.val
lemma op_bij : Function.Bijective (op (p:=p) (d:=d)) := by
  constructor
  · rintro (_|a) (_|b) h
    · rfl
    · exact False.elim (b.property h.symm)
    · exact False.elim (a.property h)
    exact congrArg some (Subtype.ext h)
  · intro x
    by_cases h : x = 0
    · exact ⟨none,h.symm⟩
    exact ⟨some ⟨x,h⟩,rfl⟩

def scale (u : (ZMod p)ˣ) : Equiv.Perm (Nonzero p d) where
  toFun x := ⟨u.val • x.val,smul_ne_zero u.ne_zero x.property⟩
  invFun x := ⟨(u⁻¹).val • x.val,smul_ne_zero (u⁻¹).ne_zero x.property⟩
  left_inv x := Subtype.ext (by dsimp only; rw [smul_smul,Units.inv_mul,one_smul])
  right_inv x := Subtype.ext (by dsimp only; rw [smul_smul,Units.mul_inv,one_smul])

def fullFrame (p d : ℕ) [Fact p.Prime] : Frame p d (Nonzero p d) where
  e := op
  inj := op_bij.1
  zero := rfl
  pos x a := scale (rep a) x
  neg x a := scale (-rep a) x
  pos_eq _ _ := rfl
  neg_eq _ _ := rfl
  outside y h := False.elim (h y rfl)

lemma abs_shift (g : V p d → ℝ) (t a : H p) (x : Nonzero p d) :
    ‖fourier g (val a • x.val)‖ =
    ‖fourier g (val (t*a) • ((scale (rep t)⁻¹ x).val))‖ := by
  change _ = ‖fourier g (val (t*a) • ((↑((rep t)⁻¹):ZMod p) • x.val))‖
  rw [smul_smul]
  unfold val
  rcases sign_prod t a with h|h
  · rw [h,Units.val_mul,mul_comm (rep t).val, mul_assoc,Units.mul_inv,mul_one]
  · rw [h,Units.val_neg,Units.val_mul,neg_mul,mul_comm (rep t).val,mul_assoc,
        Units.mul_inv,mul_one,neg_smul,fourier_neg]
    simp

theorem full_model (hp : 2 < p) (M : Mat p k) (hr : M.rank) (hz : M.nz) :
    FullModel (enum M) (ri M) (bj M) (A M) (B M) := by
  intro n _
  let R := fullFrame p n
  refine ⟨Nonzero p n,inferInstance,fun a => ch (R.e a),R.pos,R.neg,R.split hp M hr hz,
    ?_,fun _ _ => ch_norm _ _,fun _ => ch_zero _,fun a => (scale (rep a)).bijective,?_⟩
  · intro x y h
    simp_rw [← ch_neg,ch_pair]
    exact ite_eq_right (fun h' => h (R.inj h'))
  intro g
  refine ⟨avg g,fun x => fourier g x.val,fun y => ?_,fun x a => ?_,?_⟩
  · have h := Fintype.sum_bijective op op_bij (fun z => fourier g (op z) * ch (op z) y)
      (fun x => fourier g x * ch x y) (fun _ => rfl)
    rw [inversion g,← h,Fintype.sum_option]
    have he : fourier g 0 = (avg g : ℂ) := by simp [fourier,avg]
    change fourier g 0 * ch 0 y + _ = _
    rw [ch_zero,mul_one,he]
    rfl
  · change fourier g ((-val a) • x.val) = conj (fourier g (val a • x.val))
    rw [neg_smul,fourier_neg]
  · intro t
    exact ⟨scale (rep t)⁻¹, fun x a => abs_shift g t a x⟩
end Two

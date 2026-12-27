import AxisBasis
noncomputable section
namespace Two
open Finset F16 Filter
open scoped ComplexConjugate
variable {p k d n : ℕ} [Fact p.Prime]

def pairIndex (d : ℕ) : Fin (d*2) ≃ Fin d × Bool :=
  Fintype.equivOfCardEq (by simp)

def index (x : Fin (d*2) × H p) : Ax p d :=
  ((pairIndex d x.1).1,signed (x.2⁻¹,(pairIndex d x.1).2))

lemma index_bij (hp : 2 < p) (d : ℕ) : Function.Bijective (index (p:=p) (d:=d)) := by
  constructor
  · rintro ⟨i,t⟩ ⟨j,s⟩ h
    have he := (signed_bij hp).1 (congrArg Prod.snd h)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd he
    have h3 := congrArg Prod.fst he
    exact Prod.ext ((pairIndex d).injective (Prod.ext h1 h2)) (inv_injective h3)
  · rintro ⟨j,u⟩
    obtain ⟨⟨t,b⟩,e⟩ := (signed_bij hp).2 u
    refine ⟨((pairIndex d).symm (j,b),t⁻¹),?_⟩
    simp [index,e]

lemma reindex (hp : 2 < p) (M : Mat p k) (hr : M.rank) (hz : M.nz) (d : ℕ) :
    let R := axisFrame p d
    SplitRows (enum M d) (fun a => ch (R.e a))
      (fun x => R.pos (index x)) (fun x => R.neg (index x)) (ri M) (bj M) (A M) (B M) := by
  intro R
  obtain ⟨full,hf,he⟩ := R.split hp M hr hz
  refine ⟨full,hf,fun m c => ?_⟩
  have aux (T : Table (H p)) : (∑ x, slice T (R.pos (index x)) (R.neg (index x)) c) =
      ∑ x, slice T (R.pos x) (R.neg x) c :=
    Fintype.sum_bijective index (index_bij hp d) _ _ (fun _ => rfl)
  simp_rw [aux]
  exact he m c

def ac (n : ℕ) (v : H p → ℝ) (u : (ZMod p)ˣ) : ℂ := -(((n:ℝ)^(-v (cls u)) : ℝ):ℂ)

lemma ac_neg (n : ℕ) (v : H p → ℝ) (u : (ZMod p)ˣ) : ac n v (-u) = conj (ac n v u) := by
  simp [ac,cls_neg]
lemma ac_bound (n : ℕ) (v : H p → ℝ) (u : (ZMod p)ˣ) :
    ‖ac n v u‖ = (n:ℝ)^(-v (cls u)) := by
  simp [ac, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-v (cls u)))]

theorem sparse_model (hp : 2 < p) (M : Mat p k) (hr : M.rank) (hz : M.nz) :
    SparseModel (enum M) (ri M) (bj M) (A M) (B M) := by
  intro v _
  rw [frequently_atTop]
  intro N
  let j := N+1
  let n := j*2
  let c := ac n v
  let R := axisFrame p j
  refine ⟨n,by omega,j,fun y => (wave c y).re,by omega,by omega,wave_center c,
    wave_bound hp c (fun t => (n:ℝ)^(-v t)) (ac_bound n v),Ax p j,inferInstance,
    fun a => ch (R.e a),fun x => R.pos (index x),fun x => R.neg (index x),fun x => c x.2,
    reindex hp M hr hz j,fun y => ch_zero y,wave_recon c (ac_neg n v),?_,?_⟩
  · intro x a
    change ac n v ((index x).2 * -rep a) = conj (ac n v ((index x).2 * rep a))
    rw [mul_neg,ac_neg]
  · intro x a
    change ac n v ((index x).2 * rep a) = _
    have e : cls ((index x).2 * rep a) = x.2⁻¹ * a := by
      change cls (signed (x.2⁻¹,(pairIndex j x.1).2)) * cls (rep a) = _
      rw [cls_signed,rep_cls]
    unfold ac
    rw [e]; rfl
end Two

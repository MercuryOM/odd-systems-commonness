import Count
noncomputable section
namespace Two
open Finset F16
variable {p d k : ℕ} [Fact p.Prime]
abbrev Nonzero (p d : ℕ) := {x : V p d // x ≠ 0}
def direction (M : Mat p k) (i : Fin k) : Option (ZMod p) :=
  if M.a i = 0 then none else some (M.b i / M.a i)
abbrev Dir (M : Mat p k) := Set.range (direction M)
def proj (M : Mat p k) (t : Option (ZMod p)) (i : Fin k) : ZMod p :=
  match t with
  | none => M.a i
  | some u => M.b i - M.a i * u
def ray (t : Option (ZMod p)) (x : V p d) : U p d :=
  match t with
  | none => (x,0)
  | some u => (-u • x,x)

lemma proj_iff (M : Mat p k) (hz : M.nz) (t : Option (ZMod p)) (i : Fin k) :
    proj M t i = 0 ↔ direction M i = t := by
  cases t with
  | none => simp [direction,proj]
  | some u =>
    by_cases h : M.a i = 0
    · have hb := (hz i).resolve_left (not_not.mpr h)
      simp [direction,h,proj,hb]
    simp [direction,h,proj,sub_eq_zero,div_eq_iff h,mul_comm]

lemma ray_row (M : Mat p k) (t : Option (ZMod p)) (x : V p d) (i : Fin k) :
    row M (ray t x) i = proj M t i • x := by
  cases t <;> ext <;> simp [ray,row,proj]; ring

lemma ray_hit (M : Mat p k) (hz : M.nz) (u : U p d) (i : Fin k) (h : row M u i = 0) :
    ∃ x, u = ray (direction M i) x := by
  by_cases h0 : M.a i = 0
  · have hb := (hz i).resolve_left (not_not.mpr h0)
    have hs : u.2 = 0 := by
      simpa [row,h0,hb,smul_eq_zero] using h
    exact ⟨u.1,Prod.ext (by simp [direction,h0,ray]) (by simp [direction,h0,ray,hs])⟩
  refine ⟨u.2,?_⟩
  simp only [direction,h0,↓reduceIte,ray]
  refine Prod.ext ?_ rfl
  exact funext fun j => slope_zero _ _ _ _ h0 (congrFun h j)

lemma ray_ne (t : Option (ZMod p)) (x : Nonzero p d) : ray t x.val ≠ 0 := by
  cases t <;> simp [ray,x.property]

lemma ray_inj (M : Mat p k) (hz : M.nz) :
    Function.Injective (fun tx : Dir M × Nonzero p d => ray tx.1.val tx.2.val) := by
  rintro ⟨⟨t,⟨i,hi⟩⟩,x⟩ ⟨⟨s,hs⟩,y⟩ h
  change ray t x.val = ray s y.val at h
  have he : proj M t i • x.val = proj M s i • y.val := by rw [← ray_row,← ray_row,h]
  rw [(proj_iff M hz t i).mpr hi,zero_smul] at he
  have hc : proj M s i = 0 := (smul_eq_zero.mp he.symm).resolve_right y.property
  have ts := hi.symm.trans ((proj_iff M hz s i).mp hc)
  subst s
  have hxy : x = y := Subtype.ext (by cases t; exact congrArg Prod.fst h; exact congrArg Prod.snd h)
  subst y
  rfl

def partialRow (M : Mat p k) (u : U p d) := u ≠ 0 ∧ ∃ i, row M u i = 0

lemma ray_iff (M : Mat p k) (hz : M.nz) (u : U p d) :
    partialRow M u ↔ ∃ tx : Dir M × Nonzero p d, ray tx.1.val tx.2.val = u := by
  constructor
  · rintro ⟨hu,i,h⟩
    obtain ⟨x,he⟩ := ray_hit M hz u i h
    have hn : x ≠ 0 := by
      rintro rfl
      apply hu
      rw [he]
      cases direction M i <;> simp [ray]
    exact ⟨(⟨direction M i,⟨i,rfl⟩⟩,⟨x,hn⟩),he.symm⟩
  · rintro ⟨⟨⟨t,⟨i,hi⟩⟩,x⟩,rfl⟩
    exact ⟨ray_ne _ _, i,by rw [ray_row,(proj_iff M hz _ i).mpr hi,zero_smul]⟩

lemma dir_sum (M : Mat p k) (hz : M.nz) (f : U p d → ℂ) [DecidablePred (partialRow M (d:=d))] :
    (∑ u ∈ univ.filter (partialRow M), f u) =
      ∑ t : Dir M, ∑ x : Nonzero p d, f (ray t.val x.val) := by
  rw [← Fintype.sum_prod_type' (fun (t : Dir M) (x : Nonzero p d) => f (ray t.val x.val))]
  symm
  apply sum_bij (fun tx _ => ray tx.1.val tx.2.val)
  · exact fun tx _ => mem_filter.mpr ⟨mem_univ _,(ray_iff M hz _).mpr ⟨tx,rfl⟩⟩
  · exact fun _ _ _ _ h => ray_inj M hz h
  · intro u hu
    obtain ⟨tx,he⟩ := (ray_iff M hz u).mp (mem_filter.mp hu).2
    exact ⟨tx,mem_univ _,he⟩
  · intros; rfl
end Two

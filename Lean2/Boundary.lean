import Bridge
noncomputable section
namespace F16
open Finset
variable {G Ω : Type} [Fintype Ω] {k : ℕ}

def density (L : Ω → Fin k → G) (f : G → ℝ) :=
  avg fun x => ∏ i, f (L x i)
def RandomBound (L : Ω → Fin k → G) :=
  ∀ f : G → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    2/2^k ≤ density L f + density L (fun x => 1 - f x)

lemma density_eq [Nonempty Ω] (L : Ω → Fin k → G) (f : G → ℝ) :
    score L (fun x => 2*f x - 1) =
    2^k/2 * (density L f + density L (fun x => 1-f x)) - 1 := by
  have a (x : Ω) : pairScore (fun i => 2*f (L x i)-1) =
      (2^k/2) * ((∏ i, f (L x i)) + (∏ i, (1-f (L x i)))) + (-1) := by
    have hp (y : ℝ) : 1+(2*y-1) = 2*y := by ring
    have hn (y : ℝ) : 1-(2*y-1) = 2*(1-y) := by ring
    simp only [pairScore,hp,hn,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  unfold score density
  simp_rw [a]
  rw [avg_add,avg_const,avg_mul,avg_add,sub_eq_add_neg]

theorem common_iff_random [Nonempty Ω] (L : Ω → Fin k → G) : Common L ↔ RandomBound L := by
  have h2 : (0:ℝ) < 2^k := by positivity
  constructor
  · intro hc f hf
    have h := hc (fun x => 2*f x-1) (fun x => by rw [abs_le]; constructor <;> linarith [(hf x).1,(hf x).2])
    rw [density_eq] at h
    rw [div_le_iff₀ h2]
    linarith
  · intro hr g hg
    let f := fun x => (1+g x)/2
    have h := hr f (fun x => by unfold f; constructor <;> linarith [(abs_le.mp (hg x)).1,(abs_le.mp (hg x)).2])
    rw [div_le_iff₀ h2] at h
    have he : (fun x => 2*f x-1) = g := by funext; unfold f; ring
    rw [← he,density_eq]
    linarith

theorem forced_zero (L : Ω → Fin k → G) (z : G) (o : Ω) (i : Fin k)
    (forced : ∀ x, L x i = z) (unique : ∀ x, (∀ j, L x j = z) ↔ x = o)
    (large : (2:ℝ)^k < 2 * Fintype.card Ω) : ¬ Common L := by
  classical
  let : Nonempty Ω := ⟨o⟩
  intro com
  let f := fun y : G => if y = z then (1:ℝ) else 0
  have h := (common_iff_random L).mp com f (fun x => by unfold f; split <;> norm_num)
  have blue (x : Ω) : ∏ j, (1-f (L x j)) = 0 := by
    exact prod_eq_zero (mem_univ i) (by simp [f,forced])
  have red (x : Ω) : ∏ j, f (L x j) = if x = o then 1 else 0 := by
    split_ifs with hx
    · exact prod_eq_one fun j _ => by simp [f,(unique x).mpr hx j]
    have hn := mt (unique x).mp hx
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    exact prod_eq_zero (mem_univ j) (by simp [f,hj])
  unfold density avg at h
  simp only [blue,red,sum_const_zero,zero_div,add_zero,sum_ite_eq',mem_univ,ite_true] at h
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) hp] at h
  linarith

variable {S H : Type} [Fintype H] [Fintype S]
theorem too_short (A : S → H → ℕ) (B : H → ℕ) (h : ∀ s, 2 * size B - 2 < size (A s)) :
    ¬ Pass A B := by
  apply dual_blocks (d := fun _ => 0) (l := 1) (fun _ => le_rfl) zero_le_one
  intro s
  simpa [price] using h s

theorem singleton_target (A : S → H → ℕ) (B : H → ℕ)
    (hb : size B = 1) (ha : ∀ s, 0 < size (A s)) : ¬ Pass A B := by
  apply too_short
  intro s
  rw [hb]
  linarith [ha s]
end F16

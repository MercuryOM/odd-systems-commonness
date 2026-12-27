import Tails
noncomputable section
namespace F16
open Finset Real
variable {G Ω Y : Type} [Fintype G] [Fintype Ω] [Fintype Y] {k : ℕ}
def clip (a : ℝ) := max (-1) (min 1 a)
lemma clipped (a : ℝ) : |clip a| ≤ 1 := by
  rw [abs_le]
  unfold clip
  exact ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

def pairScore (v : Fin k → ℝ) :=
  ((∏ i, (1 + v i)) + (∏ i, (1 - v i))) / 2 - 1
def score (L : Ω → Fin k → G) (g : G → ℝ) :=
  avg fun x => pairScore (fun i => g (L x i))
def UniformCols (L : Ω → Fin k → G) :=
  ∀ (i : Fin k) (f : G → ℝ), avg (fun x => f (L x i)) = avg f
def Common (L : Ω → Fin k → G) :=
  ∀ g : G → ℝ, (∀ x, |g x| ≤ 1) → 0 ≤ score L g

lemma pair_bound (v : Fin k → ℝ) {C : ℝ} (h : ∀ i, 1 + |v i| ≤ C) :
    |pairScore v + 1| ≤ C^k := by
  have aux (u : Fin k → ℝ) (hu : ∀ i, |u i| ≤ C) : |∏ i, u i| ≤ C^k := by
    rw [abs_prod]
    simpa using prod_le_prod₀ (s := univ) (f := fun i => |u i|) (g := fun _ => C)
      (fun i _ => abs_nonneg _) (fun i _ => hu i)
  have hp := aux (fun i => 1 + v i) fun i => (abs_add_le _ _).trans (by simpa using h i)
  have hm := aux (fun i => 1 - v i) fun i => (abs_sub _ _).trans (by simpa using h i)
  unfold pairScore
  rw [sub_add_cancel,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_add_le _ _).trans (by linarith))

lemma clip_point (v : Fin k → ℝ) {C : ℝ} (hc : 2 ≤ C) (h : ∀ i, 1 + |v i| ≤ C) :
    pairScore (clip ∘ v) ≤ pairScore v + 2*C^k * ∑ i, bad (v i) := by
  by_cases hh : ∀ i, |v i| ≤ 1
  · have he : clip ∘ v = v := by
      funext i
      simp [clip,min_eq_right (abs_le.mp (hh i)).2,max_eq_right (abs_le.mp (hh i)).1]
    rw [he]
    simp [bad,not_lt.mpr (hh _)]
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have hb : 1 ≤ ∑ j, bad (v j) := by
    have h0 (j : Fin k) : 0 ≤ bad (v j) := by unfold bad; split <;> norm_num
    simpa [bad,hi] using single_le_sum (f := fun j => bad (v j)) (fun j _ => h0 j) (mem_univ i)
  have hc' : 0 ≤ C := by linarith
  have hl := (abs_le.mp (pair_bound v h)).1
  have hu := (abs_le.mp (pair_bound (clip ∘ v) (C := C)
    (fun j => by simp only [Function.comp_apply]; linarith [clipped (v j)]))).2
  linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 2*C^k) hb]

lemma clip_score (L : Ω → Fin k → G) (uni : UniformCols L) (g : G → ℝ)
    {C : ℝ} (hc : 2 ≤ C) (h : ∀ y, 1 + |g y| ≤ C) :
    score L (clip ∘ g) ≤ score L g + 2*C^k * ((k:ℝ) * avg (bad ∘ g)) := by
  have he : avg (fun x => ∑ i, bad (g (L x i))) = (k:ℝ) * avg (bad ∘ g) := by
    calc
      _ = ∑ i, avg (fun x => (bad ∘ g) (L x i)) := by
        unfold avg
        rw [sum_comm,sum_div]
        rfl
      _ = _ := by
        rw [sum_congr rfl (fun i _ => uni i (bad ∘ g))]
        simp
  apply (avg_le fun x => clip_point (fun i => g (L x i)) hc (fun i => h _)).trans
  rw [avg_add,avg_mul,he]
  exact le_rfl

lemma clip_estimate [Nonempty Y] {d n : ℕ} {s m : ℝ}
    (L : Ω → Fin k → (Fin d → Y)) (uni : UniformCols L)
    (f : Y → ℝ) (center : avg f = 0) (hs : 1 ≤ s) (hm : |m| ≤ 1/2)
    (hn : 1 ≤ (n:ℝ)) (hd : d ≤ n) (cap : ∀ y, (s*f y)^2 ≤ 1/(n:ℝ)) :
    let g := fun x : Fin d → Y => m + totalY f x
    score L (clip ∘ g) ≤ score L g + 2*(3*(n:ℝ))^k * ((k:ℝ) * (exp (-(1/2)*s) * (exp 1 + exp 1))) := by
  intro g
  have hf (y : Y) : |f y| ≤ 1 := by
    have h := (cap y).trans (one_div_le_one_div_of_le zero_lt_one hn)
    have hh : |s*f y| ≤ 1 := by nlinarith [sq_abs (s*f y)]
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ s)] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) hs).trans hh
  have hg (x : Fin d → Y) : 1 + |g x| ≤ 3*(n:ℝ) := by
    have ht : |totalY f x| ≤ (d:ℝ) :=
      (abs_sum_le_sum_abs ..).trans (by simpa using sum_le_sum (s := univ) (fun i _ => hf (x i)))
    dsimp [g]
    linarith [abs_add_le m (totalY f x),show (d:ℝ) ≤ n by exact_mod_cast hd]
  apply (clip_score L uni g (by linarith) hg).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_bound center (by linarith) hm hn hd cap)
      (Nat.cast_nonneg k)) (by positivity))
end F16

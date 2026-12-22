module

public import PaperLib.Combinatorics.EuclideanRamsey.Compactness

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# The Frankl–Rödl Simplex Theorem

Constructive proof of the Frankl–Rödl (1990) simplex theorem
(`Set.isEuclideanRamsey_of_affineIndependent` and
`EuclideanGeometry.isEuclideanRamsey_range_of_affineIndependent`): every finite affinely independent
subset of a real inner product space is Euclidean Ramsey.

## Main declarations

- `Set.tentWeight`, `Set.tentVec`, `Set.tentWindow`, `Set.tentConfig`: hypergraph tent
  configurations realizing discrete distance profiles inside high-dimensional Euclidean spaces.
- `Set.isEuclideanRamsey_tentConfig`: every tent configuration `tentConfig H M y` is Euclidean
  Ramsey by the multicolor uniform hypergraph Ramsey theorem (`Finset.exists_isHypergraphRamsey`).
- `Set.tentVec_dist_sq_bounds`: two-sided quadratic distance asymptotics for shifted tent vectors.
- `Set.isEuclideanRamsey_of_affineIndependent`: **Frankl–Rödl Simplex Theorem** for any finite
  affinely independent subset `S : Set E` of an arbitrary real inner product space `E`.
- `EuclideanGeometry.isEuclideanRamsey_range_of_affineIndependent`: indexed form for any finite
  affinely independent family `p : ι → E`.

## References

* Kenneth Moore, *A pyramid with a Ramsey base is Ramsey*, arXiv:2608.09649 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace Set

/-! ### 1. Discrete Tent Functions and Hypergraph Tent Configurations -/

section Tent

/-- Discrete piecewise-linear tent function $w_H(z) = \max(0, H - |z - H|)$ on `ℤ`. -/
def tentWeight (H : ℕ) (z : ℤ) : ℝ :=
  max (0 : ℝ) ((H : ℝ) - |(z : ℝ) - (H : ℝ)|)

/-- Definitional unfolding of `Set.tentWeight`. -/
theorem tentWeight_def (H : ℕ) (z : ℤ) :
    tentWeight H z = max (0 : ℝ) ((H : ℝ) - |(z : ℝ) - (H : ℝ)|) := rfl

/-- Nonnegativity of `Set.tentWeight`. -/
@[simp]
theorem tentWeight_nonneg (H : ℕ) (z : ℤ) : 0 ≤ tentWeight H z :=
  le_max_left _ _

/-- Vanishing of `Set.tentWeight H z` for `z ≤ 0`. -/
theorem tentWeight_eq_zero_of_le_zero {H : ℕ} {z : ℤ} (hz : z ≤ 0) : tentWeight H z = 0 := by
  have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz
  have hdiff : (H : ℝ) - |(z : ℝ) - (H : ℝ)| ≤ 0 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  exact max_eq_left hdiff

/-- Vanishing of `Set.tentWeight H z` for `2 * H ≤ z`. -/
theorem tentWeight_eq_zero_of_two_mul_le {H : ℕ} {z : ℤ} (hz : 2 * (H : ℤ) ≤ z) :
    tentWeight H z = 0 := by
  have hzR : 2 * (H : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hdiff : (H : ℝ) - |(z : ℝ) - (H : ℝ)| ≤ 0 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact max_eq_left hdiff

/-- Linear ramp of `Set.tentWeight H z` on `0 ≤ z ≤ H`. -/
theorem tentWeight_eq_self_of_nonneg_le {H : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hzH : z ≤ H) :
    tentWeight H z = (z : ℝ) := by
  have hz0R : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
  have hzHR : (z : ℝ) ≤ (H : ℝ) := by exact_mod_cast hzH
  have hsub : (H : ℝ) - |(z : ℝ) - (H : ℝ)| = (z : ℝ) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [tentWeight_def, hsub, max_eq_right hz0R]

/-- Descending ramp of `Set.tentWeight H z` on `H ≤ z ≤ 2 * H`. -/
theorem tentWeight_eq_two_mul_sub_of_le {H : ℕ} {z : ℤ} (hzH : (H : ℤ) ≤ z)
    (hz2H : z ≤ 2 * (H : ℤ)) : tentWeight H z = 2 * (H : ℝ) - (z : ℝ) := by
  have hzHR : (H : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzH
  have hz2HR : (z : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hz2H
  have hsub : (H : ℝ) - |(z : ℝ) - (H : ℝ)| = 2 * (H : ℝ) - (z : ℝ) := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [tentWeight_def, hsub, max_eq_right (by linarith)]

/-- `1`-Lipschitz property of `Set.tentWeight H` on `ℤ`. -/
theorem abs_tentWeight_sub_le (H : ℕ) (z₁ z₂ : ℤ) :
    |tentWeight H z₁ - tentWeight H z₂| ≤ |(z₁ : ℝ) - (z₂ : ℝ)| := by
  rw [tentWeight_def, tentWeight_def]
  have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := by
    intro a b
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      exact le_trans (by linarith) (neg_le_abs _)
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [max_eq_right ha, max_eq_right hb]
  have h1 := hmax ((H : ℝ) - |(z₁ : ℝ) - H|) ((H : ℝ) - |(z₂ : ℝ) - H|)
  have h2 : ((H : ℝ) - |(z₁ : ℝ) - H|) - ((H : ℝ) - |(z₂ : ℝ) - H|) =
      |(z₂ : ℝ) - H| - |(z₁ : ℝ) - H| := by ring
  rw [h2] at h1
  have h3 : abs (|(z₂ : ℝ) - H| - |(z₁ : ℝ) - H|) ≤ |(z₁ : ℝ) - (z₂ : ℝ)| := by
    calc abs (|(z₂ : ℝ) - H| - |(z₁ : ℝ) - H|)
        ≤ |((z₂ : ℝ) - H) - ((z₁ : ℝ) - H)| := abs_abs_sub_abs_le _ _
      _ = |(z₁ : ℝ) - (z₂ : ℝ)| := by rw [abs_sub_comm]; ring_nf
  exact h1.trans h3

/-- Tent vector `v_H(T) ∈ ℝ^N` supported on `T : Finset (Fin N)` placing weight `w_H(rank_T(i))`
at `i ∈ T`. -/
noncomputable def tentVec (H N : ℕ) (T : Finset (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ if i ∈ T then tentWeight H ((T.filter (· < i)).card : ℤ) else 0)

/-- Definitional unfolding of `Set.tentVec`. -/
theorem tentVec_def (H N : ℕ) (T : Finset (Fin N)) :
    tentVec H N T =
      WithLp.toLp 2 (fun i : Fin N ↦
        if i ∈ T then tentWeight H ((T.filter (· < i)).card : ℤ) else 0) := rfl

/-- Evaluation of `Set.tentVec` at an element `i ∈ T`. -/
@[simp]
theorem tentVec_apply_mem {H N : ℕ} {T : Finset (Fin N)} {i : Fin N} (hi : i ∈ T) :
    tentVec H N T i = tentWeight H ((T.filter (· < i)).card : ℤ) := by
  simp [tentVec_def, hi]

/-- Evaluation of `Set.tentVec` outside `T`. -/
@[simp]
theorem tentVec_apply_notMem {H N : ℕ} {T : Finset (Fin N)} {i : Fin N} (hi : i ∉ T) :
    tentVec H N T i = 0 := by
  simp [tentVec_def, hi]

private lemma tentVec_map_choose {H m N : ℕ} (u : Fin m ↪o Fin N) (S : Finset (Fin m)) :
    ∀ k : Fin N,
      (if hk : ∃ i : Fin m, u i = k then tentVec H m S hk.choose else 0) =
        tentVec H N (S.map u.toEmbedding) k := by
  intro k
  classical
  by_cases hk : ∃ i : Fin m, u i = k
  · rcases hk with ⟨i, rfl⟩
    have hchoose : (⟨i, rfl⟩ : ∃ j : Fin m, u j = u i).choose = i :=
      u.injective ((⟨i, rfl⟩ : ∃ j : Fin m, u j = u i).choose_spec)
    have hex : ∃ j : Fin m, u j = u i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte, hchoose]
    by_cases hiS : i ∈ S
    · have hmem : u i ∈ S.map u.toEmbedding := Finset.mem_map.mpr ⟨i, hiS, rfl⟩
      rw [tentVec_apply_mem hiS, tentVec_apply_mem hmem]
      have hfilt : (S.map u.toEmbedding).filter (· < u i) =
          (S.filter (· < i)).map u.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨⟨x, hxS, rfl⟩, hlt⟩
          exact ⟨x, ⟨hxS, u.lt_iff_lt.mp hlt⟩, rfl⟩
        · rintro ⟨x, ⟨hxS, hlt⟩, rfl⟩
          exact ⟨⟨x, hxS, rfl⟩, u.lt_iff_lt.mpr hlt⟩
      rw [hfilt, Finset.card_map]
    · have hmem : u i ∉ S.map u.toEmbedding := by
        intro hm
        rcases Finset.mem_map.mp hm with ⟨j, hjS, hij⟩
        exact hiS (u.injective hij ▸ hjS)
      rw [tentVec_apply_notMem hiS, tentVec_apply_notMem hmem]
  · have hmem : k ∉ S.map u.toEmbedding := by
      intro hm
      rcases Finset.mem_map.mp hm with ⟨i, _, rfl⟩
      exact hk ⟨i, rfl⟩
    simp only [hk, ↓reduceDIte]
    exact (tentVec_apply_notMem hmem).symm

/-- Shifted contiguous window `{y, y + 1, ..., y + 2 H}` inside `Fin (2 * H + 1 + M)`. -/
def tentWindow (H M : ℕ) (y : Fin (M + 1)) : Finset (Fin (2 * H + 1 + M)) :=
  Finset.univ.image fun j : Fin (2 * H + 1) ↦ ⟨y.val + j.val, by omega⟩

/-- Definitional unfolding of `Set.tentWindow`. -/
theorem tentWindow_def (H M : ℕ) (y : Fin (M + 1)) :
    tentWindow H M y = Finset.univ.image fun j : Fin (2 * H + 1) ↦ ⟨y.val + j.val, by omega⟩ := rfl

/-- Cardinality of `Set.tentWindow`. -/
@[simp]
theorem card_tentWindow (H M : ℕ) (y : Fin (M + 1)) :
    (tentWindow H M y).card = 2 * H + 1 := by
  rw [tentWindow_def, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)

/-- Membership criterion for `Set.tentWindow`. -/
@[simp]
theorem mem_tentWindow_iff {H M : ℕ} {y : Fin (M + 1)} {t : Fin (2 * H + 1 + M)} :
    t ∈ tentWindow H M y ↔ y.val ≤ t.val ∧ t.val ≤ y.val + 2 * H := by
  rw [tentWindow_def, Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩
    have hj := j.isLt
    dsimp
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨t.val - y.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩

private lemma tentWindow_filter_lt_card {H M : ℕ} {y : Fin (M + 1)}
    {t : Fin (2 * H + 1 + M)} (ht : t ∈ tentWindow H M y) :
    ((tentWindow H M y).filter (· < t)).card = t.val - y.val := by
  obtain ⟨ht1, ht2⟩ := mem_tentWindow_iff.mp ht
  have hbij :
      ((tentWindow H M y).filter (· < t)).card =
        (Finset.univ : Finset (Fin (t.val - y.val))).card := by
    refine (Finset.card_bij (fun (j : Fin (t.val - y.val)) _ ↦
        (⟨y.val + j.val, by omega⟩ : Fin (2 * H + 1 + M))) ?_ ?_ ?_).symm
    · intro j _
      rw [Finset.mem_filter, mem_tentWindow_iff]
      have hj := j.isLt
      have hy := y.isLt
      dsimp
      refine ⟨⟨by omega, by omega⟩, Fin.mk_lt_mk.mpr (by omega)⟩
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro s hs
      rw [Finset.mem_filter, mem_tentWindow_iff] at hs
      have hlt : s.val < t.val := hs.2
      exact ⟨⟨s.val - y.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
  simpa using hbij

/-- Closed-form coordinate evaluation of `tentVec` on `tentWindow`. -/
@[simp]
theorem tentVec_tentWindow_apply {H M : ℕ} (y : Fin (M + 1)) (t : Fin (2 * H + 1 + M)) :
    tentVec H (2 * H + 1 + M) (tentWindow H M y) t = tentWeight H ((t.val : ℤ) - (y.val : ℤ)) := by
  by_cases ht : t ∈ tentWindow H M y
  · obtain ⟨ht1, _⟩ := mem_tentWindow_iff.mp ht
    rw [tentVec_apply_mem ht, tentWindow_filter_lt_card ht]
    have hcast : ((t.val - y.val : ℕ) : ℤ) = (t.val : ℤ) - (y.val : ℤ) := Int.ofNat_sub ht1
    rw [hcast]
  · rw [tentVec_apply_notMem ht]
    rw [mem_tentWindow_iff, not_and_or, not_le, not_le] at ht
    rcases ht with hlt | hgt
    · exact (tentWeight_eq_zero_of_le_zero (by omega)).symm
    · exact (tentWeight_eq_zero_of_two_mul_le (by omega)).symm

/-- Finite tent configuration $P(H, M, y) \subseteq \mathbb{R}^{2H + 1 + M}$. -/
noncomputable def tentConfig {d : ℕ} (H M : ℕ) (y : Fin (d + 1) → Fin (M + 1)) :
    Set (EuclideanSpace ℝ (Fin (2 * H + 1 + M))) :=
  Set.range fun a ↦ tentVec H (2 * H + 1 + M) (tentWindow H M (y a))

/-- Every hypergraph tent configuration is Euclidean Ramsey (via
`Finset.exists_isHypergraphRamsey`). -/
theorem isEuclideanRamsey_tentConfig {d : ℕ} (H M : ℕ) (y : Fin (d + 1) → Fin (M + 1)) :
    (tentConfig H M y).IsEuclideanRamsey := by
  classical
  refine ⟨Set.finite_range _, fun r _ ↦ ?_⟩
  let K : ℕ := 2 * H + 1
  let m : ℕ := K + M
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey K (fun _ : Fin r ↦ m)
  refine ⟨N, ?_⟩
  rw [euclideanArrow_univ_iff]
  intro χ
  let c : {e : Finset (Fin N) // e.card = K} → Fin r := fun e ↦ χ (tentVec H N e.val)
  obtain ⟨col, Y, hYcard, hYmono⟩ := Finset.isHypergraphRamsey_iff.mp hN c
  let u : Fin m ↪o Fin N := Y.orderEmbOfFin hYcard
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N) :=
    fun v ↦ WithLp.toLp 2 (fun k : Fin N ↦ if hk : ∃ i : Fin m, u i = k then v hk.choose else 0)
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun v₁ v₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply, f]
    let imgU : Finset (Fin N) := Finset.univ.image u
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin N)), k ∉ imgU →
        ((if hk : ∃ i : Fin m, u i = k then v₁ hk.choose else 0) -
         (if hk : ∃ i : Fin m, u i = k then v₂ hk.choose else 0)) ^ 2 = 0 := by
      intro k _ hk
      have hno : ¬ ∃ i : Fin m, u i = k :=
        fun ⟨i, hi⟩ ↦ hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      simp [hno]
    rw [← Finset.sum_subset (Finset.subset_univ imgU) hzero,
      Finset.sum_image (fun a _ b _ hab ↦ u.injective hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [u.injective h.choose_spec]
    · exact False.elim (h ⟨i, rfl⟩)
  refine ⟨col, f '' tentConfig H M y, AreCongruent.of_isometry hf_iso hf_iso.injective, ?_⟩
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  let Ta : Finset (Fin N) := (tentWindow H M (y a)).map u.toEmbedding
  have hTa_sub : Ta ⊆ Y := by
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨i, _, rfl⟩
    exact Y.orderEmbOfFin_mem hYcard i
  have hTa_card : Ta.card = K := by
    rw [Finset.card_map, card_tentWindow]
  have hf_eq : f (tentVec H m (tentWindow H M (y a))) = tentVec H N Ta := by
    apply PiLp.ext
    intro k
    exact tentVec_map_choose u (tentWindow H M (y a)) k
  rw [hf_eq]
  exact Finset.isUniformMono_iff.mp hYmono Ta hTa_card hTa_sub

private lemma tentVec_dist_sq_bounds_le {H M : ℕ} (hMH : M < H) {y₁ y₂ : Fin (M + 1)}
    (hy : y₁.val ≤ y₂.val) :
    2 * ((H : ℝ) - M) * ((y₁.val : ℝ) - y₂.val) ^ 2 ≤
        dist (tentVec H (2 * H + 1 + M) (tentWindow H M y₁))
          (tentVec H (2 * H + 1 + M) (tentWindow H M y₂)) ^ 2 ∧
      dist (tentVec H (2 * H + 1 + M) (tentWindow H M y₁))
          (tentVec H (2 * H + 1 + M) (tentWindow H M y₂)) ^ 2 ≤
        2 * ((H : ℝ) + 2 * M) * ((y₁.val : ℝ) - y₂.val) ^ 2 := by
  let m : ℕ := 2 * H + 1 + M
  have hdist_sum :
      dist (tentVec H m (tentWindow H M y₁)) (tentVec H m (tentWindow H M y₂)) ^ 2 =
        ∑ t : Fin m,
          (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) - y₂.val)) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [PiLp.sub_apply, tentVec_tentWindow_apply, tentVec_tentWindow_apply]
  rw [hdist_sum]
  rcases eq_or_lt_of_le hy with heq | hlt
  · have hy_eq : y₁ = y₂ := Fin.ext heq
    subst hy_eq
    simp
  let Δ : ℕ := y₂.val - y₁.val
  have hΔ_pos : 1 ≤ Δ := by omega
  have hΔ_le_M : Δ ≤ M := by have := y₂.isLt; omega
  have hM_pos : 1 ≤ M := le_trans hΔ_pos hΔ_le_M
  have hy2R : (y₂.val : ℝ) = (y₁.val : ℝ) + (Δ : ℝ) := by
    exact_mod_cast (Nat.add_sub_cancel' hy).symm
  have hΔR : (y₁.val : ℝ) - y₂.val = -(Δ : ℝ) := by linarith
  have hΔ_sq : ((y₁.val : ℝ) - y₂.val) ^ 2 = (Δ : ℝ) ^ 2 := by rw [hΔR, neg_sq]
  rw [hΔ_sq]
  constructor
  · let I₁ : Finset (Fin m) :=
      Finset.univ.filter (fun t : Fin m ↦ y₂.val ≤ t.val ∧ t.val ≤ y₁.val + H)
    let I₂ : Finset (Fin m) :=
      Finset.univ.filter (fun t : Fin m ↦ y₂.val + H ≤ t.val ∧ t.val ≤ y₁.val + 2 * H)
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [I₁, I₂, Finset.mem_filter] at ht1 ht2
      omega
    have hI₁_val : ∀ t ∈ I₁,
        (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) - y₂.val)) ^ 2 =
          (Δ : ℝ) ^ 2 := by
      intro t ht
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [tentWeight_eq_self_of_nonneg_le (by omega) (by omega),
        tentWeight_eq_self_of_nonneg_le (by omega) (by omega)]
      have hlin : (((t.val : ℤ) - (y₁.val : ℤ) : ℤ) : ℝ) -
          (((t.val : ℤ) - (y₂.val : ℤ) : ℤ) : ℝ) = (Δ : ℝ) := by
        push_cast
        linarith
      exact congrArg (· ^ 2) hlin
    have hI₂_val : ∀ t ∈ I₂,
        (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) - y₂.val)) ^ 2 =
          (Δ : ℝ) ^ 2 := by
      intro t ht
      simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [tentWeight_eq_two_mul_sub_of_le (by omega) (by omega),
        tentWeight_eq_two_mul_sub_of_le (by omega) (by omega)]
      have hlin : (2 * (H : ℝ) - (((t.val : ℤ) - (y₁.val : ℤ) : ℤ) : ℝ)) -
          (2 * (H : ℝ) - (((t.val : ℤ) - (y₂.val : ℤ) : ℤ) : ℝ)) = -(Δ : ℝ) := by
        push_cast
        linarith
      rw [hlin, neg_sq]
    have hI₁_card : H - M ≤ I₁.card := by
      have hcard : (Finset.univ : Finset (Fin (H + 1 - Δ))).card ≤ I₁.card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ ⟨y₂.val + j.val, by omega⟩) ?_ ?_
        · intro j _
          simp only [Finset.mem_coe, I₁, Finset.mem_filter, Finset.mem_univ, true_and]
          have hj := j.isLt
          omega
        · intro a _ b _ hab
          exact Fin.ext (by simpa using congrArg Fin.val hab)
      simp only [Finset.card_fin] at hcard
      omega
    have hI₂_card : H - M ≤ I₂.card := by
      have hcard : (Finset.univ : Finset (Fin (H + 1 - Δ))).card ≤ I₂.card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ ⟨y₂.val + H + j.val, by omega⟩) ?_ ?_
        · intro j _
          simp only [Finset.mem_coe, I₂, Finset.mem_filter, Finset.mem_univ, true_and]
          have hj := j.isLt
          omega
        · intro a _ b _ hab
          exact Fin.ext (by simpa using congrArg Fin.val hab)
      simp only [Finset.card_fin] at hcard
      omega
    have hsub_sum : ∑ t ∈ I₁ ∪ I₂,
        (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) - y₂.val)) ^ 2 ≤
        ∑ t : Fin m, (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) -
            y₂.val)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl hI₁_val, Finset.sum_congr rfl hI₂_val,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsub_sum
    have hle_R : 2 * ((H : ℝ) - M) ≤ (I₁.card : ℝ) + (I₂.card : ℝ) := by
      have h1 : ((H - M : ℕ) : ℝ) ≤ (I₁.card : ℝ) := by exact_mod_cast hI₁_card
      have h2 : ((H - M : ℕ) : ℝ) ≤ (I₂.card : ℝ) := by exact_mod_cast hI₂_card
      have hHM : ((H - M : ℕ) : ℝ) = (H : ℝ) - M := by exact_mod_cast Int.ofNat_sub hMH.le
      linarith
    calc 2 * ((H : ℝ) - M) * (Δ : ℝ) ^ 2
        ≤ ((I₁.card : ℝ) + (I₂.card : ℝ)) * (Δ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hle_R (sq_nonneg _)
      _ = (I₁.card : ℝ) * (Δ : ℝ) ^ 2 + (I₂.card : ℝ) * (Δ : ℝ) ^ 2 := by ring
      _ ≤ ∑ t : Fin m, (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) -
          y₂.val)) ^ 2 :=
          hsub_sum
  · let J : Finset (Fin m) :=
      Finset.univ.filter (fun t : Fin m ↦ y₁.val ≤ t.val ∧ t.val ≤ y₂.val + 2 * H)
    have hzero_out : ∀ t ∈ (Finset.univ : Finset (Fin m)), t ∉ J →
        (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) - y₂.val)) ^ 2 = 0 := by
      intro t _ ht
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at ht
      rcases ht with hlow | hhi
      · rw [tentWeight_eq_zero_of_le_zero (by omega), tentWeight_eq_zero_of_le_zero (by omega)]
        norm_num
      · rw [tentWeight_eq_zero_of_two_mul_le (by omega),
          tentWeight_eq_zero_of_two_mul_le (by omega)]
        norm_num
    have hterm_le : ∀ t ∈ J,
        (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) - y₂.val)) ^ 2 ≤
            (Δ : ℝ) ^ 2 := by
      intro t _
      have habs := abs_tentWeight_sub_le H ((t.val : ℤ) - y₁.val) ((t.val : ℤ) - y₂.val)
      have hlin : (((t.val : ℤ) - (y₁.val : ℤ) : ℤ) : ℝ) -
          (((t.val : ℤ) - (y₂.val : ℤ) : ℤ) : ℝ) = (Δ : ℝ) := by
        push_cast
        linarith
      have hdiff : |(((t.val : ℤ) - (y₁.val : ℤ) : ℤ) : ℝ) -
          (((t.val : ℤ) - (y₂.val : ℤ) : ℤ) : ℝ)| = (Δ : ℝ) := by
        rw [hlin, abs_of_nonneg (Nat.cast_nonneg Δ)]
      rw [← sq_abs (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) - y₂.val))]
      exact sq_le_sq' (by linarith [abs_nonneg (tentWeight H ((t.val : ℤ) - y₁.val) -
        tentWeight H ((t.val : ℤ) - y₂.val))]) (habs.trans_eq hdiff)
    have hJ_card : J.card ≤ 2 * H + 1 + Δ := by
      have hsub : J ⊆ Finset.image (fun j : Fin (2 * H + 1 + Δ) ↦ ⟨y₁.val + j.val, by omega⟩)
          Finset.univ := by
        intro t ht
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.mem_image]
        exact ⟨⟨t.val - y₁.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    rw [← Finset.sum_subset (Finset.subset_univ J) hzero_out]
    calc ∑ t ∈ J, (tentWeight H ((t.val : ℤ) - y₁.val) - tentWeight H ((t.val : ℤ) - y₂.val)) ^ 2
        ≤ ∑ _t ∈ J, (Δ : ℝ) ^ 2 := Finset.sum_le_sum hterm_le
      _ = (J.card : ℝ) * (Δ : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((H : ℝ) + 2 * M) * (Δ : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hJ_R : (J.card : ℝ) ≤ 2 * (H : ℝ) + 1 + (Δ : ℝ) := by exact_mod_cast hJ_card
        have hΔ_M : (Δ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hΔ_le_M
        have h1_M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        linarith

/-- Two-sided quadratic distance bounds for shifted tent vectors when `M < H`. -/
theorem tentVec_dist_sq_bounds {d H M : ℕ} (hMH : M < H) (y : Fin (d + 1) → Fin (M + 1))
    (a b : Fin (d + 1)) :
    2 * ((H : ℝ) - M) * ((y a : ℝ) - (y b : ℝ)) ^ 2 ≤
        dist (tentVec H (2 * H + 1 + M) (tentWindow H M (y a)))
          (tentVec H (2 * H + 1 + M) (tentWindow H M (y b))) ^ 2 ∧
      dist (tentVec H (2 * H + 1 + M) (tentWindow H M (y a)))
          (tentVec H (2 * H + 1 + M) (tentWindow H M (y b))) ^ 2 ≤
        2 * ((H : ℝ) + 2 * M) * ((y a : ℝ) - (y b : ℝ)) ^ 2 := by
  rcases le_total (y a).val (y b).val with hle | hle
  · simpa using tentVec_dist_sq_bounds_le hMH hle
  · have hb := tentVec_dist_sq_bounds_le hMH hle
    simpa [dist_comm, sub_sq_comm] using hb

end Tent

/-! ### 2. Arbitrary-Precision Coordinate Realization via Tent Products -/

section Realization

private lemma exists_ramsey_approx_real {d : ℕ} (x : Fin (d + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (v : Fin (d + 1) → EuclideanSpace ℝ (Fin m)),
      (Set.range v).IsEuclideanRamsey ∧
        ∀ a b : Fin (d + 1), |dist (v a) (v b) ^ 2 - (x a - x b) ^ 2| < ε := by
  let xMin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  let xMax : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  let W : ℝ := xMax - xMin
  have hW_nonneg : 0 ≤ W := by
    have h0 : xMin ≤ x 0 := Finset.inf'_le x (Finset.mem_univ 0)
    have h1 : x 0 ≤ xMax := Finset.le_sup' x (Finset.mem_univ 0)
    linarith
  have hx_bound : ∀ a : Fin (d + 1), 0 ≤ x a - xMin ∧ x a - xMin ≤ W := fun a ↦
    ⟨sub_nonneg.mpr (Finset.inf'_le x (Finset.mem_univ a)),
      sub_le_sub_right (Finset.le_sup' x (Finset.mem_univ a)) xMin⟩
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 * (2 * W + 1) / ε))
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_le_of_lt (le_max_of_le_left (by norm_num)) hL_gt
  have hL_err : (2 * W + 1) / (L : ℝ) < ε / 2 := by
    have hL2 : 2 * (2 * W + 1) / ε < (L : ℝ) := lt_of_le_of_lt (le_max_right _ _) hL_gt
    rw [div_lt_iff₀ hL_pos]
    rw [div_lt_iff₀ hε] at hL2
    linarith
  let M : ℕ := Nat.ceil (W * (L : ℝ))
  have hM_le : W * (L : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  obtain ⟨H, hH_gt⟩ := exists_nat_gt (max (M : ℝ) (4 * (M : ℝ) * (W + 1) ^ 2 / ε))
  have hMH : M < H := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hH_gt
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le M) hMH
  have hH_err : (2 * (M : ℝ) / (H : ℝ)) * (W + 1) ^ 2 < ε / 2 := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) M) with hM0 | hMpos
    · have hM_zero : (M : ℝ) = 0 := hM0.symm
      simpa [hM_zero] using half_pos hε
    · have hH2 : 4 * (M : ℝ) * (W + 1) ^ 2 / ε < (H : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hH_gt
      rw [div_lt_iff₀ hε] at hH2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hH_pos]
      linarith
  let y : Fin (d + 1) → Fin (M + 1) := fun a ↦
    ⟨Nat.floor ((x a - xMin) * (L : ℝ)), Nat.lt_succ_of_le (by
      apply Nat.floor_le_of_le
      nlinarith [(hx_bound a).2])⟩
  let m : ℕ := 2 * H + 1 + M
  let sc : ℝ := ((L : ℝ) * Real.sqrt (2 * (H : ℝ)))⁻¹
  have hsc_pos : 0 < sc := inv_pos.mpr (mul_pos hL_pos (Real.sqrt_pos.mpr (by positivity)))
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin m) :=
    fun a ↦ sc • tentVec H m (tentWindow H M (y a))
  have hrange : Set.range v = (sc • ·) '' tentConfig H M y := by
    ext p
    simp only [Set.mem_range, Set.mem_image, tentConfig]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨tentVec H m (tentWindow H M (y a)), ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  refine ⟨m, v, ?_, fun a b ↦ ?_⟩
  · rw [hrange]
    exact (isEuclideanRamsey_tentConfig H M y).image_smul sc
  · have hy_approx : ∀ c : Fin (d + 1),
        (x c - xMin) * (L : ℝ) - 1 < ((y c).val : ℝ) ∧
          ((y c).val : ℝ) ≤ (x c - xMin) * (L : ℝ) := by
      intro c
      have hnn : 0 ≤ (x c - xMin) * (L : ℝ) := mul_nonneg (hx_bound c).1 hL_pos.le
      exact ⟨Nat.sub_one_lt_floor _, Nat.floor_le hnn⟩
    let qdiff : ℝ := (((y a).val : ℝ) - ((y b).val : ℝ)) / (L : ℝ)
    have hqdiff_abs : |qdiff - (x a - x b)| ≤ 1 / (L : ℝ) := by
      have h1 : (((y a).val : ℝ) - ((y b).val : ℝ)) - (x a - x b) * (L : ℝ) =
          (((y a).val : ℝ) - (x a - xMin) * (L : ℝ)) -
            (((y b).val : ℝ) - (x b - xMin) * (L : ℝ)) := by ring
      have hbd : |(((y a).val : ℝ) - ((y b).val : ℝ)) - (x a - x b) * (L : ℝ)| ≤ 1 := by
        rw [h1, abs_le]
        constructor <;> linarith [hy_approx a, hy_approx b]
      rw [show qdiff - (x a - x b) =
          ((((y a).val : ℝ) - ((y b).val : ℝ)) - (x a - x b) * (L : ℝ)) / (L : ℝ) by
            dsimp [qdiff]; field_simp [hL_pos.ne']]
      rw [abs_div, abs_of_pos hL_pos]
      exact div_le_div_of_nonneg_right hbd hL_pos.le
    have hxab_abs : |x a - x b| ≤ W := by
      rw [abs_le]
      constructor <;> linarith [(hx_bound a).1, (hx_bound a).2, (hx_bound b).1, (hx_bound b).2]
    have hqdiff_bd : |qdiff| ≤ W + 1 := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hL_gt)
      calc |qdiff| = |(qdiff - (x a - x b)) + (x a - x b)| := by ring_nf
        _ ≤ |qdiff - (x a - x b)| + |x a - x b| := abs_add_le _ _
        _ ≤ 1 / (L : ℝ) + W := add_le_add hqdiff_abs hxab_abs
        _ ≤ 1 + W := by gcongr; rw [div_le_one hL_pos]; exact hL1
        _ = W + 1 := by ring
    have hsq_approx : |qdiff ^ 2 - (x a - x b) ^ 2| < ε / 2 := by
      have hsum_bd : |qdiff + (x a - x b)| ≤ 2 * W + 1 := by
        calc |qdiff + (x a - x b)| ≤ |qdiff| + |x a - x b| := abs_add_le _ _
          _ ≤ (W + 1) + W := add_le_add hqdiff_bd hxab_abs
          _ = 2 * W + 1 := by ring
      have hmul : |qdiff ^ 2 - (x a - x b) ^ 2| ≤ (2 * W + 1) / (L : ℝ) := by
        rw [show qdiff ^ 2 - (x a - x b) ^ 2 =
            (qdiff - (x a - x b)) * (qdiff + (x a - x b)) by ring, abs_mul]
        calc |qdiff - (x a - x b)| * |qdiff + (x a - x b)|
            ≤ (1 / (L : ℝ)) * (2 * W + 1) :=
              mul_le_mul hqdiff_abs hsum_bd (abs_nonneg _) (by positivity)
          _ = (2 * W + 1) / (L : ℝ) := by ring
      exact hmul.trans_lt hL_err
    have htent := tentVec_dist_sq_bounds hMH y a b
    have hdist_sc :
        dist (v a) (v b) ^ 2 =
          sc ^ 2 * dist (tentVec H m (tentWindow H M (y a)))
            (tentVec H m (tentWindow H M (y b))) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, show v a - v b =
        sc • (tentVec H m (tentWindow H M (y a)) - tentVec H m (tentWindow H M (y b))) by
          simp [v, smul_sub],
        norm_smul, Real.norm_of_nonneg hsc_pos.le, mul_pow]
    have hsc_sq : sc ^ 2 * (2 * (H : ℝ)) * (L : ℝ) ^ 2 = 1 := by
      have hsq2H : Real.sqrt (2 * (H : ℝ)) ^ 2 = 2 * (H : ℝ) := Real.sq_sqrt (by positivity)
      dsimp [sc]
      rw [inv_pow, mul_pow, hsq2H]
      field_simp [hL_pos.ne', hH_pos.ne']
    have hdist_lo : (1 - (M : ℝ) / (H : ℝ)) * qdiff ^ 2 ≤ dist (v a) (v b) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left htent.1 (sq_nonneg sc)
      rw [← hdist_sc] at h
      calc (1 - (M : ℝ) / (H : ℝ)) * qdiff ^ 2
          = (sc ^ 2 * (2 * (H : ℝ)) * (L : ℝ) ^ 2) *
              ((1 - (M : ℝ) / (H : ℝ)) * ((((y a).val : ℝ) - (y b).val) ^ 2 / (L : ℝ) ^ 2)) := by
            dsimp [qdiff]
            rw [div_pow, hsc_sq, one_mul]
        _ = sc ^ 2 * (2 * ((H : ℝ) - M) * (((y a).val : ℝ) - (y b).val) ^ 2) := by
            field_simp [hL_pos.ne', hH_pos.ne']
        _ ≤ dist (v a) (v b) ^ 2 := h
    have hdist_hi : dist (v a) (v b) ^ 2 ≤ (1 + 2 * (M : ℝ) / (H : ℝ)) * qdiff ^ 2 := by
      have h := mul_le_mul_of_nonneg_left htent.2 (sq_nonneg sc)
      rw [← hdist_sc] at h
      refine h.trans_eq ?_
      calc sc ^ 2 * (2 * ((H : ℝ) + 2 * M) * (((y a).val : ℝ) - (y b).val) ^ 2)
          = (sc ^ 2 * (2 * (H : ℝ)) * (L : ℝ) ^ 2) *
              ((1 + 2 * (M : ℝ) / (H : ℝ)) * ((((y a).val : ℝ) -
                  (y b).val) ^ 2 / (L : ℝ) ^ 2)) := by
            field_simp [hL_pos.ne', hH_pos.ne']
        _ = (1 + 2 * (M : ℝ) / (H : ℝ)) * qdiff ^ 2 := by
            dsimp [qdiff]
            rw [div_pow, hsc_sq, one_mul]
    have hqdiff_sq_le : qdiff ^ 2 ≤ (W + 1) ^ 2 := by
      rw [← sq_abs qdiff]
      exact sq_le_sq' (by linarith [abs_nonneg qdiff, hW_nonneg]) hqdiff_bd
    have htent_approx : |dist (v a) (v b) ^ 2 - qdiff ^ 2| < ε / 2 := by
      have hM_nn : 0 ≤ (M : ℝ) / (H : ℝ) := div_nonneg (Nat.cast_nonneg _) hH_pos.le
      have hmul_le1 : ((M : ℝ) / (H : ℝ)) * qdiff ^ 2 ≤ ((M : ℝ) / (H : ℝ)) * (W + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hqdiff_sq_le hM_nn
      have htwo : 2 * (M : ℝ) / (H : ℝ) * (W + 1) ^ 2 =
          2 * ((M : ℝ) / (H : ℝ) * (W + 1) ^ 2) := by ring
      have htwo2 : 2 * (M : ℝ) / (H : ℝ) * qdiff ^ 2 =
          2 * ((M : ℝ) / (H : ℝ) * qdiff ^ 2) := by ring
      have hW_nn : 0 ≤ ((M : ℝ) / (H : ℝ)) * (W + 1) ^ 2 := mul_nonneg hM_nn (sq_nonneg _)
      rw [sub_mul, one_mul] at hdist_lo
      rw [add_mul, one_mul] at hdist_hi
      have hbd : |dist (v a) (v b) ^ 2 - qdiff ^ 2| ≤ (2 * (M : ℝ) / (H : ℝ)) * (W + 1) ^ 2 := by
        rw [abs_le]
        constructor <;> linarith [htwo, htwo2]
      exact hbd.trans_lt hH_err
    calc |dist (v a) (v b) ^ 2 - (x a - x b) ^ 2|
        = |(dist (v a) (v b) ^ 2 - qdiff ^ 2) + (qdiff ^ 2 - (x a - x b) ^ 2)| := by ring_nf
      _ ≤ |dist (v a) (v b) ^ 2 - qdiff ^ 2| + |qdiff ^ 2 - (x a - x b) ^ 2| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add htent_approx hsq_approx
      _ = ε := add_halves ε

private lemma exists_ramsey_approx_euclid {d k : ℕ}
    (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (Q : Set F) (w : Fin (k + 1) → F),
      Q.IsEuclideanRamsey ∧ (∀ a, w a ∈ Q) ∧
        ∀ a b : Fin (k + 1), |dist (w a) (w b) ^ 2 - dist (q a) (q b) ^ 2| < ε := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, {0}, fun _ ↦ 0,
      isEuclideanRamsey_singleton 0, fun _ ↦ rfl, fun a b ↦ ?_⟩
    have h0 : dist (q a) (q b) = 0 := by simp [Subsingleton.elim (q a) (q b)]
    simpa [h0] using hε
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hεd : 0 < ε / (d : ℝ) := div_pos hε (by exact_mod_cast hd)
    have hcoord : ∀ r : Fin d, ∃ (m : ℕ) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)),
        (Set.range v).IsEuclideanRamsey ∧
          ∀ a b : Fin (k + 1), |dist (v a) (v b) ^ 2 - (q a r - q b r) ^ 2| < ε / (d : ℝ) :=
      fun r ↦ exists_ramsey_approx_real (fun a ↦ q a r) hεd
    choose m v hvR hv_dist using hcoord
    let F : Type := PiLp 2 (fun r : Fin d ↦ EuclideanSpace ℝ (Fin (m r)))
    let Q : Set F := Set.euclidPi (fun r : Fin d ↦ Set.range (v r))
    let w : Fin (k + 1) → F := fun a ↦ WithLp.toLp 2 (fun r ↦ v r a)
    refine ⟨F, inferInstance, inferInstance, Q, w, IsEuclideanRamsey.euclidPi hvR,
      fun a ↦ Set.mem_euclidPi_iff.mpr fun r ↦ ⟨a, rfl⟩, fun a b ↦ ?_⟩
    have hw_dist : dist (w a) (w b) ^ 2 = ∑ r : Fin d, dist (v r a) (v r b) ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [PiLp.sub_apply, dist_eq_norm]
    have hq_dist : dist (q a) (q b) ^ 2 = ∑ r : Fin d, (q a r - q b r) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [hw_dist, hq_dist, ← Finset.sum_sub_distrib]
    calc |∑ r : Fin d, (dist (v r a) (v r b) ^ 2 - (q a r - q b r) ^ 2)|
        ≤ ∑ r : Fin d, |dist (v r a) (v r b) ^ 2 - (q a r - q b r) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _r : Fin d, ε / (d : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ hv_dist r a b
      _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [(by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)]

end Realization

/-! ### 3. Polarized Gram Matrices, Spectral Realization, and Simplex Perturbation -/

section GramAndSimplex

private abbrev SymPair (k : ℕ) : Type := {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2}

private lemma nonempty_symPair {k : ℕ} (hk : 0 < k) : Nonempty (SymPair k) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩⟩

private def symDistTable {k : ℕ} (D : SymPair k → ℝ) (a b : Fin (k + 1)) : ℝ :=
  if h : a < b then D ⟨(a, b), h⟩ else if h' : b < a then D ⟨(b, a), h'⟩ else 0

private lemma symDistTable_self {k : ℕ} (D : SymPair k → ℝ) (a : Fin (k + 1)) :
    symDistTable D a a = 0 := by
  simp [symDistTable]

private lemma symDistTable_comm {k : ℕ} (D : SymPair k → ℝ) (a b : Fin (k + 1)) :
    symDistTable D a b = symDistTable D b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [symDistTable, h, h.not_gt]
  · rfl
  · simp [symDistTable, h, h.not_gt]

private lemma symDistTable_lt {k : ℕ} (D : SymPair k → ℝ) {a b : Fin (k + 1)} (hab : a < b) :
    symDistTable D a b = D ⟨(a, b), hab⟩ := by
  simp [symDistTable, hab]

private noncomputable def polarGram {k : ℕ} (D : SymPair k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    (symDistTable D 0 i.succ + symDistTable D 0 j.succ - symDistTable D i.succ j.succ) / 2

private lemma isHermitian_polarGram {k : ℕ} (D : SymPair k → ℝ) : (polarGram D).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, polarGram, Matrix.of_apply,
    symDistTable_comm D i.succ j.succ]
  ring

private lemma polarGram_of_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (p : Fin (k + 1) → E) :
    polarGram (fun s : SymPair k ↦ dist (p s.val.1) (p s.val.2) ^ 2) =
      Matrix.of fun i j : Fin k ↦ ⟪p i.succ - p 0, p j.succ - p 0⟫ := by
  ext i j
  simp only [polarGram, Matrix.of_apply]
  have hsym : ∀ a b : Fin (k + 1),
      symDistTable (fun s : SymPair k ↦ dist (p s.val.1) (p s.val.2) ^ 2) a b =
        dist (p a) (p b) ^ 2 := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [symDistTable, h]
    · simp [symDistTable]
    · simp [symDistTable, h, h.not_gt, dist_comm]
  have h1 : dist (p 0) (p i.succ) ^ 2 = ‖p i.succ - p 0‖ ^ 2 := by rw [dist_comm, dist_eq_norm]
  have h2 : dist (p 0) (p j.succ) ^ 2 = ‖p j.succ - p 0‖ ^ 2 := by rw [dist_comm, dist_eq_norm]
  have h3 : dist (p i.succ) (p j.succ) ^ 2 = ‖(p i.succ - p 0) - (p j.succ - p 0)‖ ^ 2 := by
    rw [dist_eq_norm, show p i.succ - p j.succ = (p i.succ - p 0) - (p j.succ - p 0) by abel]
  rw [hsym, hsym, hsym, h1, h2, h3, norm_sub_sq_real (p i.succ - p 0) (p j.succ - p 0)]
  ring

private lemma posDef_polarGram_of_affineIndependent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    {p : Fin (k + 1) → E} (hp : AffineIndependent ℝ p) :
    (polarGram (fun s : SymPair k ↦ dist (p s.val.1) (p s.val.2) ^ 2)).PosDef := by
  let D : SymPair k → ℝ := fun s ↦ dist (p s.val.1) (p s.val.2) ^ 2
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_polarGram D, fun x hx ↦ ?_⟩
  rw [star_trivial, polarGram_of_dist]
  have hquad : x ⬝ᵥ ((Matrix.of fun i j : Fin k ↦ ⟪p i.succ - p 0, p j.succ - p 0⟫) *ᵥ x) =
      ‖∑ i : Fin k, x i • (p i.succ - p 0)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  have hlin : LinearIndependent ℝ (fun i : Fin k ↦ p i.succ - p 0) := by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp hp
    let e : Fin k ≃ {x : Fin (k + 1) // x ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun y ↦ y.val.pred y.property
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun y ↦ Subtype.ext (Fin.succ_pred y.val y.property) }
    exact hli.comp e e.injective
  have hne : ∑ i : Fin k, x i • (p i.succ - p 0) ≠ 0 := by
    intro hzero
    exact hx (funext ((linearIndependent_iff'.mp hlin) Finset.univ x hzero · (Finset.mem_univ _)))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

private lemma exists_pos_posDef_of_posDef {k : ℕ} (hk : 0 < k)
    {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosDef) :
    ∃ η : ℝ, 0 < η ∧ ∀ H : Matrix (Fin k) (Fin k) ℝ,
      H.IsHermitian → (∀ i j, |H i j - G i j| < η) → H.PosDef := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let hH_G : G.IsHermitian := hG.isHermitian
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hH_G.eigenvalues
  have hlamMin_pos : 0 < lamMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hG.eigenvalues_pos i
  refine ⟨lamMin / (k : ℝ), div_pos hlamMin_pos (by exact_mod_cast hk), fun H hH hclose ↦ ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx ↦ ?_⟩
  rw [star_trivial]
  let U : Matrix (Fin k) (Fin k) ℝ := hH_G.eigenvectorUnitary
  let y : Fin k → ℝ := Uᵀ *ᵥ x
  have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
    have hU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hH_G.eigenvectorUnitary
    calc y ⬝ᵥ y = (x ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ x) := by rw [← Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x U (Uᵀ *ᵥ x)).symm
      _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hU, Matrix.one_mulVec]
  have hG_quad : lamMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G *ᵥ x) := by
    have hspec : G = U * Matrix.diagonal hH_G.eigenvalues * Uᵀ := by
      have hs := hH_G.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.comp_def] using hs
    have hrewrite : x ⬝ᵥ (G *ᵥ x) = ∑ i : Fin k, hH_G.eigenvalues i * (y i) ^ 2 := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show x ᵥ* U = Uᵀ *ᵥ x from (Matrix.mulVec_transpose U x).symm]
      simp only [y, dotProduct, sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal]
      ring
    rw [hrewrite, ← hy_norm]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right
      (Finset.inf'_le hH_G.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
  have hx_pos : 0 < x ⬝ᵥ x := by
    have hsum : x ⬝ᵥ x = ∑ i : Fin k, (x i) ^ 2 := by
      simp [dotProduct, sq]
    rw [hsum]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hdiff_lt : |x ⬝ᵥ ((H - G) *ᵥ x)| < lamMin * (x ⬝ᵥ x) := by
    let δmax : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin k × Fin k ↦ |H p.1 p.2 - G p.1 p.2|)
    have hδmax_lt : δmax < lamMin / (k : ℝ) := (Finset.sup'_lt_iff _).mpr fun p _ ↦ hclose p.1 p.2
    have hcs : (∑ i : Fin k, |x i|) ^ 2 ≤ (k : ℝ) * (x ⬝ᵥ x) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
      simpa [dotProduct, sq] using h
    have h1 : |x ⬝ᵥ ((H - G) *ᵥ x)| ≤ δmax * (∑ i : Fin k, |x i|) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
      calc |∑ i : Fin k, x i * ∑ j : Fin k, (H i j - G i j) * x j|
          ≤ ∑ i : Fin k, |x i * ∑ j : Fin k, (H i j - G i j) * x j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, |x i| * ∑ j : Fin k, δmax * |x j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |∑ j : Fin k, (H i j - G i j) * x j|
              ≤ ∑ j : Fin k, |(H i j - G i j) * x j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin k, δmax * |x j| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (Finset.le_sup' (fun p : Fin k × Fin k ↦ |H p.1 p.2 - G p.1 p.2|)
                  (Finset.mem_univ (i, j))) (abs_nonneg _)
        _ = ∑ i : Fin k, ∑ j : Fin k, δmax * (|x i| * |x j|) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = δmax * (∑ i : Fin k, |x i|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h2 : δmax * (∑ i : Fin k, |x i|) ^ 2 ≤ δmax * ((k : ℝ) * (x ⬝ᵥ x)) :=
      mul_le_mul_of_nonneg_left hcs (le_trans (abs_nonneg _) (Finset.le_sup'
        (fun p : Fin k × Fin k ↦ |H p.1 p.2 - G p.1 p.2|) (Finset.mem_univ (⟨0, hk⟩, ⟨0, hk⟩))))
    have h3 : δmax * ((k : ℝ) * (x ⬝ᵥ x)) < (lamMin / (k : ℝ)) * ((k : ℝ) * (x ⬝ᵥ x)) :=
      mul_lt_mul_of_pos_right hδmax_lt (mul_pos hk_pos hx_pos)
    have h4 : (lamMin / (k : ℝ)) * ((k : ℝ) * (x ⬝ᵥ x)) = lamMin * (x ⬝ᵥ x) := by
      field_simp [hk_pos.ne']
    exact (h1.trans h2).trans_lt (h3.trans_eq h4)
  have hsplit : x ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ (G *ᵥ x) + x ⬝ᵥ ((H - G) *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    ring
  linarith [(abs_lt.mp hdiff_lt).1]

private lemma exists_pos_posDef_polarGram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k)
    {p : Fin (k + 1) → E} (hp : AffineIndependent ℝ p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D' : SymPair k → ℝ,
      (∀ s, |D' s - dist (p s.val.1) (p s.val.2) ^ 2| < ε) → (polarGram D').PosDef := by
  let dp : SymPair k → ℝ := fun s ↦ dist (p s.val.1) (p s.val.2) ^ 2
  obtain ⟨η, hη, hopen⟩ := exists_pos_posDef_of_posDef hk (posDef_polarGram_of_affineIndependent hp)
  refine ⟨(2 / 3 : ℝ) * η, by positivity,
    fun D' hD' ↦ hopen _ (isHermitian_polarGram D') fun i j ↦ ?_⟩
  have hsym_diff :
      ∀ a b : Fin (k + 1), |symDistTable D' a b - symDistTable dp a b| < (2 / 3 : ℝ) * η := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · rw [symDistTable_lt D' h, symDistTable_lt dp h]
      exact hD' ⟨(a, b), h⟩
    · simpa [symDistTable_self] using (by positivity : 0 < (2 / 3 : ℝ) * η)
    · rw [symDistTable_comm D' a b, symDistTable_comm dp a b,
        symDistTable_lt D' h, symDistTable_lt dp h]
      exact hD' ⟨(b, a), h⟩
  simp only [polarGram, Matrix.of_apply]
  have hcomb :
      ((symDistTable D' 0 i.succ + symDistTable D' 0 j.succ - symDistTable D' i.succ j.succ) / 2) -
        ((symDistTable dp 0 i.succ + symDistTable dp 0 j.succ -
          symDistTable dp i.succ j.succ) / 2) =
      ((symDistTable D' 0 i.succ - symDistTable dp 0 i.succ) +
        (symDistTable D' 0 j.succ - symDistTable dp 0 j.succ) -
        (symDistTable D' i.succ j.succ - symDistTable dp i.succ j.succ)) / 2 := by ring
  rw [hcomb, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(symDistTable D' 0 i.succ - symDistTable dp 0 i.succ) +
      (symDistTable D' 0 j.succ - symDistTable dp 0 j.succ) -
      (symDistTable D' i.succ j.succ - symDistTable dp i.succ j.succ)| ≤
      |symDistTable D' 0 i.succ - symDistTable dp 0 i.succ| +
        |symDistTable D' 0 j.succ - symDistTable dp 0 j.succ| +
        |symDistTable D' i.succ j.succ - symDistTable dp i.succ j.succ| := by
    calc _ ≤ |(symDistTable D' 0 i.succ - symDistTable dp 0 i.succ) +
          (symDistTable D' 0 j.succ - symDistTable dp 0 j.succ)| +
          |symDistTable D' i.succ j.succ - symDistTable dp i.succ j.succ| := abs_sub _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  have hlt1 := hsym_diff 0 i.succ
  have hlt2 := hsym_diff 0 j.succ
  have hlt3 := hsym_diff i.succ j.succ
  linarith

private lemma exists_points_of_posDef_polarGram {k : ℕ} {D' : SymPair k → ℝ}
    (hpos : (polarGram D').PosDef) :
    ∃ q : Fin (k + 1) → EuclideanSpace ℝ (Fin k),
      ∀ a b : Fin (k + 1), dist (q a) (q b) ^ 2 = symDistTable D' a b := by
  let H := polarGram D'
  let hH := hpos.isHermitian
  let q : Fin (k + 1) → EuclideanSpace ℝ (Fin k) :=
    Fin.cons 0 fun i ↦ WithLp.toLp 2 fun r : Fin k ↦
      Real.sqrt (hH.eigenvalues r) * hH.eigenvectorUnitary i r
  have hspec : ∀ i j : Fin k,
      H i j =
        ∑ r : Fin k, hH.eigenvectorUnitary i r * hH.eigenvalues r * hH.eigenvectorUnitary j r := by
    intro i j
    have hs := hH.spectral_theorem
    have hij := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M i j) hs
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, id_eq] at hij
    change H i j = _ at hij
    rw [hij]
  have hinner : ∀ i j : Fin k, ⟪q i.succ, q j.succ⟫ = H i j := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [q, Fin.cons_succ, star_trivial, dotProduct, WithLp.ofLp_toLp]
    rw [hspec i j]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsqrt : Real.sqrt (hH.eigenvalues r) * Real.sqrt (hH.eigenvalues r) = hH.eigenvalues r :=
      Real.mul_self_sqrt (hpos.eigenvalues_pos r).le
    calc (Real.sqrt (hH.eigenvalues r) * hH.eigenvectorUnitary j r) *
          (Real.sqrt (hH.eigenvalues r) * hH.eigenvectorUnitary i r)
        = (Real.sqrt (hH.eigenvalues r) * Real.sqrt (hH.eigenvalues r)) *
            (hH.eigenvectorUnitary i r * hH.eigenvectorUnitary j r) := by ring
      _ = hH.eigenvectorUnitary i r * hH.eigenvalues r * hH.eigenvectorUnitary j r := by
          rw [hsqrt]; ring
  have hq0 : q 0 = 0 := Fin.cons_zero _ _
  refine ⟨q, fun a b ↦ ?_⟩
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [hq0, symDistTable_self]
  · rw [hq0, dist_zero_left, ← real_inner_self_eq_norm_sq, hinner j j]
    simp [H, polarGram, symDistTable_self]
  · rw [hq0, dist_zero_right, ← real_inner_self_eq_norm_sq, hinner i i, symDistTable_comm]
    simp [H, polarGram, symDistTable_self]
  · rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hinner i i, hinner j j, hinner i j]
    simp only [H, polarGram, Matrix.of_apply, symDistTable_self]
    ring

private def simplexVecZero (ι : Type*) : ι → ℝ := fun _ ↦ -1

private noncomputable def simplexVec {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι) : ι → ℝ :=
  fun i ↦ (if i = t then (Fintype.card ι + 1 : ℝ) else 0) - 1

private lemma exists_pos_convex_comb_of_simplex_perturbation {ι : Type*}
    [Fintype ι] [DecidableEq ι] (D : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (Dtilde₀ : ι → ℝ) (Dtilde : ι → ι → ℝ),
      (∀ i, |Dtilde₀ i - (D i + δ * simplexVecZero ι i)| < τ) →
      (∀ t i, |Dtilde t i - (D i + δ * simplexVec t i)| < τ) →
      ∃ (μ₀ : ℝ) (μ : ι → ℝ), 0 < μ₀ ∧ (∀ t, 0 < μ t) ∧
        (∀ i, μ₀ * Dtilde₀ i + ∑ t : ι, μ t * Dtilde t i = D i) := by
  let N : ℝ := Fintype.card ι
  let M₀ : Matrix ι ι ℝ := Matrix.of fun i t ↦ simplexVec t i
  let v₀ : ι → ℝ := fun _ ↦ 1
  let M₀_inv : Matrix ι ι ℝ := ((N + 1)⁻¹) • (1 + Matrix.of fun _ _ ↦ (1 : ℝ))
  have hN1 : N + 1 ≠ 0 := by positivity
  have hM₀_mul_inv : M₀ * M₀_inv = 1 := by
    ext i j
    simp only [M₀, M₀_inv, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, simplexVec, smul_eq_mul]
    have hsum : ∑ t : ι, ((if i = t then N + 1 else 0) - 1) *
        ((if t = j then (1 : ℝ) else 0) + 1) = if i = j then N + 1 else 0 := by
      have hterm : ∀ t : ι, ((if i = t then N + 1 else 0) - 1) *
          ((if t = j then (1 : ℝ) else 0) + 1) =
          (if i = t then if t = j then N + 1 else 0 else 0) +
            (if i = t then N + 1 else 0) - (if t = j then 1 else 0) - 1 := fun t ↦ by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ t : ι, (if i = t then if t = j then N + 1 else 0 else 0) =
          if i = j then N + 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ hti; simp [hti.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hs2 : ∑ t : ι, (if i = t then N + 1 else 0) = N + 1 := by
        simp [Finset.sum_ite_eq, Finset.mem_univ]
      have hs3 : ∑ t : ι, (if t = j then (1 : ℝ) else 0) = 1 := by
        simp [Finset.sum_ite_eq', Finset.mem_univ]
      have hs4 : ∑ _t : ι, (1 : ℝ) = N := by simp [N]
      rw [hs1, hs2, hs3, hs4]
      ring
    have hfac :
        ∑ k : ι, ((if i = k then (Fintype.card ι : ℝ) + 1 else 0) - 1) *
            ((N + 1)⁻¹ * ((if k = j then (1 : ℝ) else 0) + 1)) =
          (N + 1)⁻¹ * ∑ k : ι, ((if i = k then N + 1 else 0) - 1) *
            ((if k = j then (1 : ℝ) else 0) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp [N]; ring
    rw [hfac, hsum]
    split_ifs <;> simp [hN1]
  have hM₀_inv_mul : M₀_inv * M₀ = 1 := mul_eq_one_comm.mp hM₀_mul_inv
  have hM₀_det_ne : M₀.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hM₀_mul_inv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hM₀_det_sq_pos : 0 < M₀.det ^ 2 := sq_pos_of_ne_zero hM₀_det_ne
  have hM₀_adj : M₀.adjugate = M₀.det • M₀_inv := by
    have h1 : M₀ * M₀.adjugate = M₀ * (M₀.det • M₀_inv) := by
      rw [Matrix.mul_adjugate, Matrix.mul_smul, hM₀_mul_inv]
    have h2 := congrArg (M₀_inv * ·) h1
    simpa [← Matrix.mul_assoc, hM₀_inv_mul] using h2
  have hM₀_inv_v₀ : M₀_inv *ᵥ v₀ = fun _ ↦ 1 := by
    ext i
    have hones : ∀ j : ι, M₀_inv i j * v₀ j = (N + 1)⁻¹ * ((if i = j then (1 : ℝ) else 0) + 1) :=
      fun j ↦ by simp [M₀_inv, v₀, Matrix.one_apply]; split_ifs <;> ring
    calc (M₀_inv *ᵥ v₀) i
        = ∑ j : ι, M₀_inv i j * v₀ j := rfl
      _ = ∑ j : ι, (N + 1)⁻¹ * ((if i = j then (1 : ℝ) else 0) + 1) :=
          Finset.sum_congr rfl fun j _ ↦ hones j
      _ = (N + 1)⁻¹ * (1 + N) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp [N]
      _ = 1 := by field_simp [hN1]; ring
  have hμ_eval : ∀ t : ι, M₀.det * (M₀.adjugate *ᵥ v₀) t = M₀.det ^ 2 := by
    intro t
    rw [hM₀_adj, Matrix.smul_mulVec, hM₀_inv_v₀]
    simp [sq]
  let toMat : (ι × ι → ℝ) → Matrix ι ι ℝ := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  let f₀ : (ι × ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦ (toMat p.1).det ^ 2
  let f : ι → (ι × ι → ℝ) × (ι → ℝ) → ℝ :=
    fun t p ↦ (toMat p.1).det * ((toMat p.1).adjugate *ᵥ p.2) t
  have htoMat_cont : Continuous toMat :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
  have hf₀_cont : Continuous f₀ :=
    (Continuous.matrix_det (htoMat_cont.comp continuous_fst)).pow 2
  have hf_cont : ∀ t : ι, Continuous (f t) := fun t ↦ by
    refine (Continuous.matrix_det (htoMat_cont.comp continuous_fst)).mul ?_
    have hadj : Continuous (fun p : (ι × ι → ℝ) × (ι → ℝ) ↦ (toMat p.1).adjugate) :=
      Continuous.matrix_adjugate (htoMat_cont.comp continuous_fst)
    exact (continuous_apply t).comp (hadj.matrix_mulVec continuous_snd)
  have hopen₀ : IsOpen {p : (ι × ι → ℝ) × (ι → ℝ) | 0 < f₀ p} :=
    isOpen_lt continuous_const hf₀_cont
  have hopen_t : ∀ t : ι, IsOpen {p : (ι × ι → ℝ) × (ι → ℝ) | 0 < f t p} := fun t ↦
    isOpen_lt continuous_const (hf_cont t)
  let U : Set ((ι × ι → ℝ) × (ι → ℝ)) :=
    {p | 0 < f₀ p} ∩ ⋂ t : ι, {p | 0 < f t p}
  have hU_open : IsOpen U := hopen₀.inter (isOpen_iInter_of_finite hopen_t)
  let m₀Vec : ι × ι → ℝ := fun ij ↦ M₀ ij.1 ij.2
  have hm₀_eq : toMat m₀Vec = M₀ := rfl
  have hU_mem : (m₀Vec, v₀) ∈ U := ⟨by simpa [f₀, hm₀_eq] using hM₀_det_sq_pos,
    Set.mem_iInter.mpr fun t ↦ by simpa [f, hm₀_eq, hμ_eval t] using hM₀_det_sq_pos⟩
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp hU_open (m₀Vec, v₀) hU_mem
  refine ⟨δ * ρ, mul_pos hδ hρ_pos, fun Dtilde₀ Dtilde h0 ht ↦ ?_⟩
  let mVec : ι × ι → ℝ := fun ij ↦ (Dtilde ij.2 ij.1 - D ij.1) / δ
  let M : Matrix ι ι ℝ := toMat mVec
  let v : ι → ℝ := fun i ↦ -(Dtilde₀ i - D i) / δ
  have hm_dist : dist mVec m₀Vec < ρ := by
    rw [dist_pi_lt_iff hρ_pos]
    rintro ⟨i, t⟩
    rw [Real.dist_eq]
    have hdiff : mVec (i, t) - m₀Vec (i, t) = (Dtilde t i - (D i + δ * simplexVec t i)) / δ := by
      simp only [mVec, m₀Vec, M₀, Matrix.of_apply]
      field_simp [hδ.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
    exact (ht t i).trans_eq (mul_comm δ ρ)
  have hv_dist : dist v v₀ < ρ := by
    rw [dist_pi_lt_iff hρ_pos]
    intro i
    rw [Real.dist_eq]
    have hdiff : v i - v₀ i = -(Dtilde₀ i - (D i + δ * simplexVecZero ι i)) / δ := by
      simp only [v, v₀, simplexVecZero]
      field_simp [hδ.ne']
      ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos hδ, div_lt_iff₀ hδ]
    exact (h0 i).trans_eq (mul_comm δ ρ)
  have hp_mem : (mVec, v) ∈ U := hρ_ball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hm_dist, hv_dist⟩)
  let c₀ : ℝ := f₀ (mVec, v)
  let c : ι → ℝ := fun t ↦ f t (mVec, v)
  have hc₀_pos : 0 < c₀ := hp_mem.1
  have hc_pos : ∀ t : ι, 0 < c t := fun t ↦ Set.mem_iInter.mp hp_mem.2 t
  let S : ℝ := c₀ + ∑ t : ι, c t
  have hS_pos : 0 < S :=
    add_pos_of_pos_of_nonneg hc₀_pos (Finset.sum_nonneg fun t _ ↦ (hc_pos t).le)
  refine ⟨c₀ / S, fun t ↦ c t / S, div_pos hc₀_pos hS_pos, fun t ↦ div_pos (hc_pos t) hS_pos,
    fun i ↦ ?_⟩
  have hid : M *ᵥ (M.adjugate *ᵥ v) = M.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hid_i : ∑ t : ι, M i t * (M.adjugate *ᵥ v) t = M.det * v i :=
    congrFun hid i
  have hc₀_eq : c₀ * (-v i) = M.det * (-(M.det * v i)) := by
    dsimp [c₀, f₀, M]
    ring
  have hct_eq : ∑ t : ι, c t * M i t = M.det * ∑ t : ι, M i t * (M.adjugate *ᵥ v) t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [c, f, M]
    ring
  have hcomb0 : c₀ * (-v i) + ∑ t : ι, c t * M i t = 0 := by
    rw [hc₀_eq, hct_eq, hid_i]
    ring
  have hsum_comb : c₀ * (Dtilde₀ i - D i) + ∑ t : ι, c t * (Dtilde t i - D i) = 0 := by
    have hmul : δ * (c₀ * (-v i) + ∑ t : ι, c t * M i t) = 0 := by rw [hcomb0, mul_zero]
    rw [mul_add, Finset.mul_sum] at hmul
    convert hmul using 1
    congr 1
    · dsimp [v]
      field_simp [hδ.ne']
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [M, toMat, mVec]
      field_simp [hδ.ne']
  have hsum_eq : c₀ * Dtilde₀ i + ∑ t : ι, c t * Dtilde t i = S * D i := by
    have hsub : c₀ * Dtilde₀ i + ∑ t : ι, c t * Dtilde t i - S * D i =
        c₀ * (Dtilde₀ i - D i) + ∑ t : ι, c t * (Dtilde t i - D i) := by
      simp only [S, add_mul, Finset.sum_mul, Finset.sum_sub_distrib, mul_sub]
      ring
    linarith [hsum_comb]
  calc (c₀ / S) * Dtilde₀ i + ∑ t : ι, (c t / S) * Dtilde t i
      = (c₀ * Dtilde₀ i) / S + ∑ t : ι, (c t * Dtilde t i) / S := by
        simp_rw [div_mul_eq_mul_div]
    _ = (c₀ * Dtilde₀ i + ∑ t : ι, c t * Dtilde t i) / S := by
        rw [← Finset.sum_div, ← add_div]
    _ = (S * D i) / S := by rw [hsum_eq]
    _ = D i := by field_simp [hS_pos.ne']

end GramAndSimplex

/-! ### 4. The Frankl–Rödl Simplex Theorem -/

section SimplexTheorem

private theorem isEuclideanRamsey_of_affineIndependent_fin {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {p : Fin n → E} (hp : AffineIndependent ℝ p) : (Set.range p).IsEuclideanRamsey := by
  classical
  cases n with
  | zero =>
    have : Set.range p = ∅ := Set.range_eq_empty p
    rw [this]
    exact isEuclideanRamsey_empty
  | succ k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : Set.range p = {p 0} := by
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨a, ha⟩ ↦ by rw [Fin.eq_zero a] at ha; exact ha.symm,
          fun hx ↦ ⟨0, hx.symm⟩⟩
      rw [this]
      exact isEuclideanRamsey_singleton (p 0)
    · have : Nonempty (SymPair k) := nonempty_symPair hk
      let dp : SymPair k → ℝ := fun s ↦ dist (p s.val.1) (p s.val.2) ^ 2
      obtain ⟨ε, hε, hpos_eps⟩ := exists_pos_posDef_polarGram hk hp
      let Np : ℕ := Fintype.card (SymPair k)
      let δ : ℝ := ε / (2 * ((Np : ℝ) + 1))
      have hδ_pos : 0 < δ := by positivity
      let D₀ : SymPair k → ℝ := fun s ↦ dp s + δ * simplexVecZero (SymPair k) s
      let Dt : SymPair k → SymPair k → ℝ := fun t s ↦ dp s + δ * simplexVec t s
      have hD₀_pos : (polarGram D₀).PosDef := by
        refine hpos_eps D₀ fun s ↦ ?_
        have hs : |D₀ s - dp s| = δ := by
          simp [D₀, simplexVecZero, abs_of_pos hδ_pos]
        rw [hs]
        have hgt1 : (1 : ℝ) < 2 * ((Np : ℝ) + 1) := by
          have : (0 : ℝ) ≤ (Np : ℝ) := Nat.cast_nonneg Np
          linarith
        exact div_lt_self hε hgt1
      have hDt_pos : ∀ t : SymPair k, (polarGram (Dt t)).PosDef := fun t ↦ by
        refine hpos_eps (Dt t) fun s ↦ ?_
        have hNp_pos : (1 : ℝ) ≤ (Fintype.card (SymPair k) : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := SymPair k)
        have hs : |Dt t s - dp s| ≤ δ * (Np : ℝ) := by
          dsimp [Dt, simplexVec, Np]
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
          refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
          split_ifs <;> rw [abs_le] <;> constructor <;>
            linarith [show (0 : ℝ) ≤ (Fintype.card (SymPair k) : ℝ) from Nat.cast_nonneg _]
        have hlt : δ * (Np : ℝ) < ε := by
          dsimp [δ]
          have hNp : (0 : ℝ) ≤ (Np : ℝ) := Nat.cast_nonneg Np
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((Np : ℝ) + 1))]
          nlinarith
        exact hs.trans_lt hlt
      obtain ⟨τ, hτ_pos, hcomb⟩ := exists_pos_convex_comb_of_simplex_perturbation dp hδ_pos
      obtain ⟨q₀, hq₀⟩ := exists_points_of_posDef_polarGram hD₀_pos
      have hqt_ex : ∀ t : SymPair k, ∃ q : Fin (k + 1) → EuclideanSpace ℝ (Fin k),
          ∀ a b : Fin (k + 1), dist (q a) (q b) ^ 2 = symDistTable (Dt t) a b :=
        fun t ↦ exists_points_of_posDef_polarGram (hDt_pos t)
      choose qt hqt using hqt_ex
      obtain ⟨F₀, _, _, Q₀, u₀, hQ₀_ram, hu₀_mem, hu₀_approx⟩ :=
        exists_ramsey_approx_euclid q₀ hτ_pos
      have hu_ex : ∀ t : SymPair k,
          ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
            (Q : Set F) (u : Fin (k + 1) → F),
            Q.IsEuclideanRamsey ∧ (∀ a, u a ∈ Q) ∧
              ∀ a b : Fin (k + 1), |dist (u a) (u b) ^ 2 - dist (qt t a) (qt t b) ^ 2| < τ :=
        fun t ↦ exists_ramsey_approx_euclid (qt t) hτ_pos
      choose Ft instN Ft_inst Qt ut hQt_ram hut_mem hut_approx using hu_ex
      let Dtilde₀ : SymPair k → ℝ := fun s ↦ dist (u₀ s.val.1) (u₀ s.val.2) ^ 2
      let Dtilde : SymPair k → SymPair k → ℝ := fun t s ↦ dist (ut t s.val.1) (ut t s.val.2) ^ 2
      have h0_close : ∀ s : SymPair k, |Dtilde₀ s - D₀ s| < τ := fun s ↦ by
        have hq : dist (q₀ s.val.1) (q₀ s.val.2) ^ 2 = D₀ s := by
          rw [hq₀ s.val.1 s.val.2, symDistTable_lt D₀ s.property]
        simpa [Dtilde₀, hq] using hu₀_approx s.val.1 s.val.2
      have ht_close : ∀ t s : SymPair k, |Dtilde t s - Dt t s| < τ := fun t s ↦ by
        have hq : dist (qt t s.val.1) (qt t s.val.2) ^ 2 = Dt t s := by
          rw [hqt t s.val.1 s.val.2, symDistTable_lt (Dt t) s.property]
        simpa [Dtilde, hq] using hut_approx t s.val.1 s.val.2
      obtain ⟨μ₀, μ, hμ₀_pos, hμ_pos, hμ_eq⟩ := hcomb Dtilde₀ Dtilde h0_close ht_close
      let Q_tail : Set (PiLp 2 Ft) :=
        Set.euclidPi (fun t : SymPair k ↦ (Real.sqrt (μ t) • ·) '' Qt t)
      have hQ_tail_ram : Q_tail.IsEuclideanRamsey :=
        IsEuclideanRamsey.euclidPi (E := Ft) fun t ↦ (hQt_ram t).image_smul (Real.sqrt (μ t))
      let Q_prod : Set (WithLp 2 (F₀ × PiLp 2 Ft)) :=
        ((Real.sqrt μ₀ • ·) '' Q₀).euclidProd Q_tail
      have hQ_prod_ram : Q_prod.IsEuclideanRamsey :=
        (hQ₀_ram.image_smul (Real.sqrt μ₀)).euclidProd hQ_tail_ram
      let diag : Fin (k + 1) → WithLp 2 (F₀ × PiLp 2 Ft) := fun a ↦
        WithLp.toLp 2 (Real.sqrt μ₀ • u₀ a, WithLp.toLp 2 fun t ↦ Real.sqrt (μ t) • ut t a)
      have hdiag_sub : Set.range diag ⊆ Q_prod := by
        rintro _ ⟨a, rfl⟩
        rw [Set.toLp_mem_euclidProd_iff]
        refine ⟨⟨u₀ a, hu₀_mem a, rfl⟩, ?_⟩
        rw [Set.mem_euclidPi_iff]
        intro t
        exact ⟨ut t a, hut_mem t a, rfl⟩
      have hdiag_dist : ∀ a b : Fin (k + 1), dist (diag a) (diag b) = dist (p a) (p b) := by
        intro a b
        rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
        have hfst : ‖Real.sqrt μ₀ • u₀ a - Real.sqrt μ₀ • u₀ b‖ ^ 2 =
            μ₀ * dist (u₀ a) (u₀ b) ^ 2 := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hμ₀_pos.le, ← dist_eq_norm]
        have hsnd : ‖(WithLp.toLp 2 fun t ↦ Real.sqrt (μ t) • ut t a) -
            (WithLp.toLp 2 fun t ↦ Real.sqrt (μ t) • ut t b)‖ ^ 2 =
            ∑ t : SymPair k, μ t * dist (ut t a) (ut t b) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [PiLp.sub_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hμ_pos t).le,
            ← dist_eq_norm]
        have hsum_sq : dist (diag a) (diag b) ^ 2 =
            μ₀ * dist (u₀ a) (u₀ b) ^ 2 + ∑ t : SymPair k, μ t * dist (ut t a) (ut t b) ^ 2 := by
          rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
          change ‖Real.sqrt μ₀ • u₀ a - Real.sqrt μ₀ • u₀ b‖ ^ 2 +
            ‖(WithLp.toLp 2 fun t ↦ Real.sqrt (μ t) • ut t a) -
              (WithLp.toLp 2 fun t ↦ Real.sqrt (μ t) • ut t b)‖ ^ 2 = _
          rw [hfst, hsnd]
        rw [hsum_sq]
        rcases lt_trichotomy a b with h | rfl | h
        · exact hμ_eq ⟨(a, b), h⟩
        · simp
        · simpa only [Dtilde₀, Dtilde, dp, dist_comm] using hμ_eq ⟨(b, a), h⟩
      have hdiag_ram : (Set.range diag).IsEuclideanRamsey := hQ_prod_ram.mono hdiag_sub
      have hcong : (Set.range diag).AreCongruent (Set.range p) := by
        let f : Set.range diag → Set.range p :=
            fun x ↦ ⟨p x.property.choose, x.property.choose, rfl⟩
        have hf_bij : Function.Bijective f := by
          constructor
          · intro x y hxy
            have hpa : p x.property.choose = p y.property.choose := congrArg Subtype.val hxy
            have h0 : dist (diag x.property.choose) (diag y.property.choose) = 0 := by
              rw [hdiag_dist, hpa, dist_self]
            have heq : diag x.property.choose = diag y.property.choose := dist_eq_zero.mp h0
            exact Subtype.ext (x.property.choose_spec.symm.trans (heq.trans y.property.choose_spec))
          · rintro ⟨_, a, rfl⟩
            let x : Set.range diag := ⟨diag a, a, rfl⟩
            have hpa : p x.property.choose = p a := by
              have h0 : dist (p x.property.choose) (p a) = 0 := by
                rw [← hdiag_dist, x.property.choose_spec, dist_self]
              exact dist_eq_zero.mp h0
            exact ⟨x, Subtype.ext hpa⟩
        refine ⟨Equiv.ofBijective f hf_bij, congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ ?_⟩
        simp only [Equiv.ofBijective_apply, f]
        rw [← hdiag_dist x₁.property.choose x₂.property.choose, x₁.property.choose_spec,
            x₂.property.choose_spec]
      exact hdiag_ram.of_areCongruent hcong

/-- **Frankl–Rödl Simplex Theorem**: every finite affinely independent configuration `S : Set E`
in a real inner product space `E` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_of_affineIndependent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_fin : S.Finite)
    (hS_indep : AffineIndependent ℝ (Subtype.val : S → E)) : S.IsEuclideanRamsey := by
  have : Finite S := hS_fin.to_subtype
  let n : ℕ := Nat.card S
  let e : Fin n ≃ S := (Finite.equivFin S).symm
  let p : Fin n → E := fun i ↦ (e i : E)
  have hp_indep : AffineIndependent ℝ p := hS_indep.comp_embedding e.toEmbedding
  have hrange : Set.range p = S := by
    ext x
    simp only [Set.mem_range, p]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rw [← hrange]
  exact isEuclideanRamsey_of_affineIndependent_fin hp_indep

end SimplexTheorem

end Set

namespace EuclideanGeometry

/-- **Frankl–Rödl Simplex Theorem** (indexed form): the range of any finite affinely independent
family `p : ι → E` in a real inner product space `E` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_range_of_affineIndependent {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι]
    {p : ι → E} (hp : AffineIndependent ℝ p) : (Set.range p).IsEuclideanRamsey :=
  Set.isEuclideanRamsey_of_affineIndependent (Set.finite_range p) hp.range

end EuclideanGeometry

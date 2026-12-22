module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Order-Six Cardinality Spectrum of Quantum Latin Squares

This module develops projective ray-counting bounds for rectangular and square arrays of nonzero
vectors over a division ring, proves general lower bounds and the `n + 1` cardinality obstruction
for `n × n` arrays in `ℂ^n` with orthonormal rows, constructs the classical cyclic-shift
realization of cardinality `n`, and establishes unconditional necessary bounds and boundary
results (`c = 6` attained, `c = 7` excluded, and `6 ≤ c ≤ 36 ∧ c ≠ 7` necessary) for the
order-six cardinality spectrum.

## Main definitions

- `PaperLib.QuantumLatinSquare.projectiveRayCard`: the number of distinct projective rays
  represented by an `ι × κ` array of nonzero vectors in a module over a division ring.

## Main results

- `PaperLib.QuantumLatinSquare.projectiveRayCard_def`,
  `PaperLib.QuantumLatinSquare.projectiveRayCard_eq_card_image`: definitional and `Finset.image`
  characterizations of `projectiveRayCard`.
- `PaperLib.QuantumLatinSquare.projectiveRayCard_eq_zero_of_isEmpty_left`,
  `PaperLib.QuantumLatinSquare.projectiveRayCard_eq_zero_of_isEmpty_right`,
  `PaperLib.QuantumLatinSquare.projectiveRayCard_const`: exact ray counts `0` and `1` for empty
  and nonempty constant arrays.
- `PaperLib.QuantumLatinSquare.projectiveRayCard_le_card_prod`,
  `PaperLib.QuantumLatinSquare.projectiveRayCard_le_sq`: universal upper bounds `≤ |ι| * |κ|` and
  `≤ |ι|^2`.
- `PaperLib.QuantumLatinSquare.le_projectiveRayCard_of_injOn`,
  `PaperLib.QuantumLatinSquare.projectiveRayCard_le_of_forall_exists_mk`: subset-injectivity lower
  bound and ray-cover upper bound for `projectiveRayCard`.
- `PaperLib.QuantumLatinSquare.le_projectiveRayCard_of_orthonormal_rows`: every `n × n` array in
  `EuclideanSpace ℂ (Fin n)` with orthonormal rows represents at least `n` projective rays.
- `PaperLib.QuantumLatinSquare.projectiveRayCard_ne_succ_of_orthonormal_rows`: no `n × n` array
  in `EuclideanSpace ℂ (Fin n)` with orthonormal rows represents `n + 1` projective rays.
- `PaperLib.QuantumLatinSquare.projectiveRayCard_bounds_of_orthonormal_rows`: combined necessary
  bounds `n ≤ c ∧ c ≤ n ^ 2 ∧ c ≠ n + 1` for every `n × n` array in `EuclideanSpace ℂ (Fin n)`
  with orthonormal rows.
- `PaperLib.QuantumLatinSquare.exists_orthonormal_shift_rayCard_eq`: existence of an `n × n`
  array in `EuclideanSpace ℂ (Fin n)` with orthonormal rows and columns representing `n`
  projective rays.
- `PaperLib.QuantumLatinSquare.exists_orthonormal_rayCard_six`,
  `PaperLib.QuantumLatinSquare.not_exists_orthonormal_rayCard_seven`,
  `PaperLib.QuantumLatinSquare.orthonormal_rayCard_six_mem_bounds`: unconditional order-six
  realization at `c = 6`, exclusion at `c = 7`, and necessary spectrum bounds
  `6 ≤ c ∧ c ≤ 36 ∧ c ≠ 7`.

## References

- B. Musto and J. Vicary, *Quantum Latin squares and unitary error bases*, Quantum Information
  and Computation (2016), `doi:10.26421/qic16.15-16-4`.
- D. Goyeneche, Z. Raissi, S. Di Martino, and K. Życzkowski, *Entanglement and quantum
  combinatorial designs*, Physical Review A (2018), `doi:10.1103/physreva.97.062326`.
- I. Nechita and J. Pillet, *SudoQ -- a quantum variant of the popular game*, Quantum Information
  and Computation (2021), `doi:10.26421/qic21.9-10-4`.
- J. Dénes and A. D. Keedwell, *Latin Squares and their Applications*, Academic Press (2015),
  `doi:10.1016/c2014-0-03412-0`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press (2012),
  `doi:10.1017/cbo9781139020411`.
* Aishwarya P. Das, Durgesh Kumar, *A Quantum Latin Square of Order Six with Cardinality 29*,
  arXiv:2608.12607 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace PaperLib.QuantumLatinSquare

section ProjectiveRayCard

universe u v

/-- The number of distinct projective rays in `ℙ 𝕜 E` represented by an `ι × κ` array `Φ` of
nonzero vectors. -/
noncomputable def projectiveRayCard {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ]
    (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) : ℕ :=
  @Finset.card (ℙ 𝕜 E)
    (@Finset.image (ι × κ) (ℙ 𝕜 E) (Classical.decEq (ℙ 𝕜 E))
      (fun p : ι × κ ↦ Projectivization.mk 𝕜 (Φ p.1 p.2) (hne p.1 p.2))
      Finset.univ)

/-- Definitional unfolding of `PaperLib.QuantumLatinSquare.projectiveRayCard`. -/
theorem projectiveRayCard_def {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ]
    (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) :
    projectiveRayCard (𝕜 := 𝕜) Φ hne =
      @Finset.card (ℙ 𝕜 E)
        (@Finset.image (ι × κ) (ℙ 𝕜 E) (Classical.decEq (ℙ 𝕜 E))
          (fun p : ι × κ ↦ Projectivization.mk 𝕜 (Φ p.1 p.2) (hne p.1 p.2))
          Finset.univ) :=
  (rfl)

/-- Characterization of `PaperLib.QuantumLatinSquare.projectiveRayCard` via `Finset.image` for any
`DecidableEq` instance on `ℙ 𝕜 E`. -/
theorem projectiveRayCard_eq_card_image {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ]
    [DecidableEq (ℙ 𝕜 E)] (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) :
    projectiveRayCard (𝕜 := 𝕜) Φ hne =
      (Finset.univ.image fun p : ι × κ ↦
        Projectivization.mk 𝕜 (Φ p.1 p.2) (hne p.1 p.2)).card := by
  rw [projectiveRayCard_def]
  congr!

/-- The projective ray count of an array with empty row index type is `0`. -/
@[simp]
theorem projectiveRayCard_eq_zero_of_isEmpty_left {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ] [IsEmpty ι]
    (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) :
    projectiveRayCard (𝕜 := 𝕜) Φ hne = 0 := by
  classical
  rw [projectiveRayCard_eq_card_image (𝕜 := 𝕜)]
  simp

/-- The projective ray count of an array with empty column index type is `0`. -/
@[simp]
theorem projectiveRayCard_eq_zero_of_isEmpty_right {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ] [IsEmpty κ]
    (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) :
    projectiveRayCard (𝕜 := 𝕜) Φ hne = 0 := by
  classical
  rw [projectiveRayCard_eq_card_image (𝕜 := 𝕜)]
  simp

/-- A nonempty constant array of a nonzero vector `v` represents exactly `1` projective ray. -/
@[simp]
theorem projectiveRayCard_const {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (v : E) (hv : v ≠ 0) :
    projectiveRayCard (𝕜 := 𝕜) (fun (_ : ι) (_ : κ) ↦ v) (fun _ _ ↦ hv) = 1 := by
  classical
  rw [projectiveRayCard_eq_card_image (𝕜 := 𝕜)]
  rw [Finset.image_const Finset.univ_nonempty]
  exact Finset.card_singleton _

/-- The projective ray count of an `ι × κ` array is at most `Fintype.card ι * Fintype.card κ`. -/
theorem projectiveRayCard_le_card_prod {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ]
    (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) :
    projectiveRayCard (𝕜 := 𝕜) Φ hne ≤ Fintype.card ι * Fintype.card κ := by
  classical
  rw [projectiveRayCard_eq_card_image (𝕜 := 𝕜)]
  exact Finset.card_image_le.trans (by simp [Fintype.card_prod])

/-- The projective ray count of a square `ι × ι` array is at most `Fintype.card ι ^ 2`. -/
theorem projectiveRayCard_le_sq {𝕜 : Type u} {E : Type v} {ι : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι]
    (Φ : ι → ι → E) (hne : ∀ i j, Φ i j ≠ 0) :
    projectiveRayCard (𝕜 := 𝕜) Φ hne ≤ Fintype.card ι ^ 2 :=
  (projectiveRayCard_le_card_prod (𝕜 := 𝕜) Φ hne).trans (by rw [sq])

/-- Any subset `s` of positions on which the ray map is injective gives a lower bound
`s.card ≤ projectiveRayCard Φ hne`. -/
theorem le_projectiveRayCard_of_injOn {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ]
    (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) (s : Finset (ι × κ))
    (hinj : Set.InjOn (fun p : ι × κ ↦ Projectivization.mk 𝕜 (Φ p.1 p.2) (hne p.1 p.2)) s) :
    s.card ≤ projectiveRayCard (𝕜 := 𝕜) Φ hne := by
  classical
  rw [projectiveRayCard_eq_card_image (𝕜 := 𝕜)]
  calc s.card
    _ = (s.image fun p : ι × κ ↦ Projectivization.mk 𝕜 (Φ p.1 p.2) (hne p.1 p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.image fun p : ι × κ ↦
          Projectivization.mk 𝕜 (Φ p.1 p.2) (hne p.1 p.2)).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ s))

/-- If every entry of `Φ` lies on one of `m` projective rays `v : Fin m → ℙ 𝕜 E`, then
`projectiveRayCard Φ hne ≤ m`. -/
theorem projectiveRayCard_le_of_forall_exists_mk {𝕜 : Type u} {E : Type v} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ]
    (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) {m : ℕ} (v : Fin m → ℙ 𝕜 E)
    (hcover : ∀ i j, ∃ a, Projectivization.mk 𝕜 (Φ i j) (hne i j) = v a) :
    projectiveRayCard (𝕜 := 𝕜) Φ hne ≤ m := by
  classical
  rw [projectiveRayCard_eq_card_image (𝕜 := 𝕜)]
  have hsub :
      (Finset.univ.image fun p : ι × κ ↦ Projectivization.mk 𝕜 (Φ p.1 p.2) (hne p.1 p.2)) ⊆
        Finset.univ.image v := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
    rcases hcover p.1 p.2 with ⟨a, ha⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end ProjectiveRayCard

section OrthonormalBounds

private theorem orthonormal_ray_injective {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℂ v)
    (hne : ∀ j, v j ≠ 0) :
    Function.Injective fun j : Fin n ↦ Projectivization.mk ℂ (v j) (hne j) := by
  intro j₁ j₂ h
  by_contra hne_j
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff ℂ (v j₁) (v j₂) (hne j₁) (hne j₂)).mp h
  have horth := orthonormal_iff_ite.mp hv
  have h0 : inner ℂ (v j₁) (v j₂) = 0 := by
    simpa [hne_j] using horth j₁ j₂
  have h1 : inner ℂ (v j₂) (v j₂) = 1 := by
    simpa using horth j₂ j₂
  rw [← ha, Units.smul_def, inner_smul_left, h1, mul_one] at h0
  have ha0 : (a : ℂ) = 0 := by
    simpa using congrArg (starRingEnd ℂ) h0
  exact a.ne_zero ha0

private theorem orthonormal_sum_repr {n : ℕ} (hn : 0 < n)
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℂ v)
    (x : EuclideanSpace ℂ (Fin n)) :
    (∑ j : Fin n, inner ℂ (v j) x • v j) = x := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b := basisOfOrthonormalOfCardEqFinrank hv (by simp)
  have hb : ⇑b = v := coe_basisOfOrthonormalOfCardEqFinrank hv _
  have hx : x = ∑ k : Fin n, b.repr x k • v k := by
    conv_lhs => rw [← b.sum_repr x]
    simp [hb]
  refine Eq.trans ?_ hx.symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  conv_lhs => rw [hx]
  exact hv.inner_right_fintype (b.repr x) j

/-- Every `n × n` array in `EuclideanSpace ℂ (Fin n)` with orthonormal rows represents at least
`n` distinct projective rays. -/
theorem le_projectiveRayCard_of_orthonormal_rows {n : ℕ}
    (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hne : ∀ i j, Φ i j ≠ 0) :
    n ≤ projectiveRayCard (𝕜 := ℂ) Φ hne := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · let i₀ : Fin n := ⟨0, hn⟩
    let s : Finset (Fin n × Fin n) := Finset.univ.image fun j : Fin n ↦ (i₀, j)
    have hs_card : s.card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      simp
    have hinj :
        Set.InjOn
          (fun p : Fin n × Fin n ↦ Projectivization.mk ℂ (Φ p.1 p.2) (hne p.1 p.2)) s := by
      intro p₁ hp₁ p₂ hp₂ hp
      rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, rfl⟩
      have hj : j₁ = j₂ := orthonormal_ray_injective (hrow i₀) (hne i₀) hp
      rw [hj]
    exact hs_card.symm.trans_le (le_projectiveRayCard_of_injOn (𝕜 := ℂ) Φ hne s hinj)

/-- No `n × n` array in `EuclideanSpace ℂ (Fin n)` with orthonormal rows can represent exactly
`n + 1` projective rays. -/
theorem projectiveRayCard_ne_succ_of_orthonormal_rows {n : ℕ}
    (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hne : ∀ i j, Φ i j ≠ 0) :
    projectiveRayCard (𝕜 := ℂ) Φ hne ≠ n + 1 := by
  classical
  intro hcard
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp at hcard
  let ray : Fin n → Fin n → ℙ ℂ (EuclideanSpace ℂ (Fin n)) :=
    fun i j ↦ Projectivization.mk ℂ (Φ i j) (hne i j)
  let R : Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))) :=
    Finset.univ.image fun p : Fin n × Fin n ↦ ray p.1 p.2
  have hR_card : R.card = n + 1 := by
    rw [← projectiveRayCard_eq_card_image (𝕜 := ℂ) Φ hne, hcard]
  let Rrow : Fin n → Finset (ℙ ℂ (EuclideanSpace ℂ (Fin n))) :=
    fun i ↦ Finset.univ.image (ray i)
  have hRrow_sub : ∀ i, Rrow i ⊆ R := by
    intro i r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hRrow_card : ∀ i, (Rrow i).card = n := by
    intro i
    rw [Finset.card_image_of_injective _ (orthonormal_ray_injective (hrow i) (hne i))]
    simp
  have hdiff_card : ∀ i, (R \ Rrow i).card = 1 := by
    intro i
    rw [Finset.card_sdiff_of_subset (hRrow_sub i), hR_card, hRrow_card i]
    omega
  have hex_miss : ∀ i, ∃ q, q ∈ R ∧ q ∉ Rrow i ∧ ∀ r ∈ R, r ≠ q → r ∈ Rrow i := by
    intro i
    rcases Finset.card_eq_one.mp (hdiff_card i) with ⟨q, hq⟩
    refine ⟨q, ?_, ?_, ?_⟩
    · have : q ∈ R \ Rrow i := by rw [hq]; exact Finset.mem_singleton_self q
      exact (Finset.mem_sdiff.mp this).1
    · have : q ∈ R \ Rrow i := by rw [hq]; exact Finset.mem_singleton_self q
      exact (Finset.mem_sdiff.mp this).2
    · intro r hr hrq
      by_contra hnr
      have : r ∈ R \ Rrow i := Finset.mem_sdiff.mpr ⟨hr, hnr⟩
      rw [hq, Finset.mem_singleton] at this
      exact hrq this
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨q₀, hq₀R, hq₀_not, hq₀_mem⟩ := hex_miss i₀
  rcases Finset.mem_image.mp hq₀R with ⟨⟨i₁, j₀⟩, _, hray_i₁⟩
  obtain ⟨q₁, hq₁R, hq₁_not, hq₁_mem⟩ := hex_miss i₁
  have hq₀₁ : q₀ ≠ q₁ := by
    intro heq
    apply hq₁_not
    rw [← heq, ← hray_i₁]
    exact Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩
  have hq₁_in_i₀ : q₁ ∈ Rrow i₀ := hq₀_mem q₁ hq₁R hq₀₁.symm
  rcases Finset.mem_image.mp hq₁_in_i₀ with ⟨jStar, _, hjStar⟩
  have hq₀_in_i₁ : q₀ ∈ Rrow i₁ := hq₁_mem q₀ hq₀R hq₀₁
  rcases Finset.mem_image.mp hq₀_in_i₁ with ⟨kStar, _, hkStar⟩
  have horth_other : ∀ j : Fin n, j ≠ jStar → inner ℂ (Φ i₀ j) (Φ i₁ kStar) = 0 := by
    intro j hj
    have hj_mem : ray i₀ j ∈ Rrow i₀ := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hj_ne_q₁ : ray i₀ j ≠ q₁ := by
      intro heq
      apply hj
      exact orthonormal_ray_injective (hrow i₀) (hne i₀) (heq.trans hjStar.symm)
    have hj_in_i₁ : ray i₀ j ∈ Rrow i₁ := hq₁_mem (ray i₀ j) (hRrow_sub i₀ hj_mem) hj_ne_q₁
    rcases Finset.mem_image.mp hj_in_i₁ with ⟨k, _, hk⟩
    have hk_ne : k ≠ kStar := by
      intro heq
      apply hq₀_not
      rw [← hkStar, ← heq, hk]
      exact hj_mem
    obtain ⟨a, ha⟩ :=
      (Projectivization.mk_eq_mk_iff ℂ (Φ i₁ k) (Φ i₀ j) (hne i₁ k) (hne i₀ j)).mp hk
    have hinner : inner ℂ (Φ i₁ k) (Φ i₁ kStar) = 0 := (hrow i₁).inner_eq_zero hk_ne
    rw [← ha, Units.smul_def, inner_smul_left] at hinner
    rcases mul_eq_zero.mp hinner with ha0 | hres
    · exfalso
      exact a.ne_zero (by simpa using congrArg (starRingEnd ℂ) ha0)
    · exact hres
  have hexp : Φ i₁ kStar = inner ℂ (Φ i₀ jStar) (Φ i₁ kStar) • Φ i₀ jStar := by
    conv_lhs => rw [← orthonormal_sum_repr hn (hrow i₀) (Φ i₁ kStar)]
    exact Finset.sum_eq_single jStar
      (fun j _ hj ↦ by rw [horth_other j hj, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ jStar) h)
  have hc_ne : inner ℂ (Φ i₀ jStar) (Φ i₁ kStar) ≠ 0 := by
    intro hc0
    apply hne i₁ kStar
    rw [hexp, hc0, zero_smul]
  have hray_eq : ray i₁ kStar = ray i₀ jStar := by
    refine (Projectivization.mk_eq_mk_iff ℂ
      (Φ i₁ kStar) (Φ i₀ jStar) (hne i₁ kStar) (hne i₀ jStar)).mpr ?_
    exact ⟨Units.mk0 _ hc_ne, hexp.symm⟩
  exact hq₀₁ (hkStar.symm.trans (hray_eq.trans hjStar))

/-- For every `n : ℕ`, the cyclic-shift array `(i, j) ↦ e_{i + j}` in `EuclideanSpace ℂ (Fin n)`
has orthonormal rows and columns and represents exactly `n` projective rays. -/
theorem exists_orthonormal_shift_rayCard_eq (n : ℕ) :
    ∃ Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n),
      (∀ i, Orthonormal ℂ (Φ i)) ∧
      (∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) ∧
      ∃ hne : ∀ i j, Φ i j ≠ 0, projectiveRayCard (𝕜 := ℂ) Φ hne = n := by
  let Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n) :=
    fun i j ↦ EuclideanSpace.single (i + j) (1 : ℂ)
  have hsingle : Orthonormal ℂ fun k : Fin n ↦ EuclideanSpace.single k (1 : ℂ) :=
    EuclideanSpace.orthonormal_single
  have hrow : ∀ i, Orthonormal ℂ (Φ i) :=
    fun i ↦ hsingle.comp (fun j : Fin n ↦ i + j) (add_right_injective i)
  have hcol : ∀ j, Orthonormal ℂ (fun i ↦ Φ i j) :=
    fun j ↦ hsingle.comp (fun i : Fin n ↦ i + j) (add_left_injective j)
  have hne : ∀ i j, Φ i j ≠ 0 := fun i j ↦ (hrow i).ne_zero j
  refine ⟨Φ, hrow, hcol, hne,
    le_antisymm ?_ (le_projectiveRayCard_of_orthonormal_rows Φ hrow hne)⟩
  let v : Fin n → ℙ ℂ (EuclideanSpace ℂ (Fin n)) :=
    fun k ↦ Projectivization.mk ℂ (EuclideanSpace.single k (1 : ℂ)) (hsingle.ne_zero k)
  exact projectiveRayCard_le_of_forall_exists_mk (𝕜 := ℂ) Φ hne v fun i j ↦ ⟨i + j, rfl⟩

/-- Every `n × n` array in `EuclideanSpace ℂ (Fin n)` with orthonormal rows has projective ray
cardinality `c` satisfying `n ≤ c`, `c ≤ n ^ 2`, and `c ≠ n + 1`. -/
theorem projectiveRayCard_bounds_of_orthonormal_rows {n : ℕ}
    (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hne : ∀ i j, Φ i j ≠ 0) :
    n ≤ projectiveRayCard (𝕜 := ℂ) Φ hne ∧
      projectiveRayCard (𝕜 := ℂ) Φ hne ≤ n ^ 2 ∧
      projectiveRayCard (𝕜 := ℂ) Φ hne ≠ n + 1 :=
  ⟨le_projectiveRayCard_of_orthonormal_rows Φ hrow hne,
    by simpa using projectiveRayCard_le_sq (𝕜 := ℂ) Φ hne,
    projectiveRayCard_ne_succ_of_orthonormal_rows Φ hrow hne⟩

end OrthonormalBounds

section OrderSixSpectrum

/-- Unconditional order-six witness realizing cardinality `6` via the cyclic shift array. -/
theorem exists_orthonormal_rayCard_six :
    ∃ Φ : Fin 6 → Fin 6 → EuclideanSpace ℂ (Fin 6),
      (∀ i, Orthonormal ℂ (Φ i)) ∧
      (∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) ∧
      ∃ hne : ∀ i j, Φ i j ≠ 0, projectiveRayCard (𝕜 := ℂ) Φ hne = 6 :=
  exists_orthonormal_shift_rayCard_eq 6

/-- Unconditional proof that no `6 × 6` array in `EuclideanSpace ℂ (Fin 6)` with orthonormal
rows and columns can realize cardinality `7`. -/
theorem not_exists_orthonormal_rayCard_seven :
    ¬ ∃ Φ : Fin 6 → Fin 6 → EuclideanSpace ℂ (Fin 6),
      (∀ i, Orthonormal ℂ (Φ i)) ∧
      (∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) ∧
      ∃ hne : ∀ i j, Φ i j ≠ 0, projectiveRayCard (𝕜 := ℂ) Φ hne = 7 := by
  rintro ⟨Φ, hrow, _, hne, hc⟩
  exact projectiveRayCard_ne_succ_of_orthonormal_rows Φ hrow hne hc

/-- Every projective ray cardinality `c` realized by a `6 × 6` array in `EuclideanSpace ℂ (Fin 6)`
with orthonormal rows and columns satisfies `6 ≤ c ∧ c ≤ 36 ∧ c ≠ 7`. -/
theorem orthonormal_rayCard_six_mem_bounds {c : ℕ}
    (h : ∃ Φ : Fin 6 → Fin 6 → EuclideanSpace ℂ (Fin 6),
      (∀ i, Orthonormal ℂ (Φ i)) ∧
      (∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) ∧
      ∃ hne : ∀ i j, Φ i j ≠ 0, projectiveRayCard (𝕜 := ℂ) Φ hne = c) :
    6 ≤ c ∧ c ≤ 36 ∧ c ≠ 7 := by
  rcases h with ⟨Φ, hrow, _, hne, rfl⟩
  have hb := projectiveRayCard_bounds_of_orthonormal_rows Φ hrow hne
  exact ⟨hb.1, hb.2.1.trans (by norm_num), hb.2.2⟩

end OrderSixSpectrum

end PaperLib.QuantumLatinSquare

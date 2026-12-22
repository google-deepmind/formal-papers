module

public import PaperLib.Geometry.Euclidean.CupCap.Basic

/-!
# The Second Erdős–Szekeres Theorem on Planar Cups and Caps

This module builds on `PaperLib.Geometry.Euclidean.CupCap.Basic` to formalize affine
transformations on cups and caps, containment predicates `EuclideanGeometry.HasCup`,
`EuclideanGeometry.HasCap`, `EuclideanGeometry.IsCupCapFree`, the shared-endpoint extension
dichotomy, separated-union gluing and translational separation, the exact Second Erdős–Szekeres
Theorem `EuclideanGeometry.planarCupCapRamsey_eq`, and explicit non-vacuity and sharpness
witnesses.

## Main declarations

* `EuclideanGeometry.isCupSeq_add_right_iff`, `EuclideanGeometry.isCupSeq_planarAnisoScale_iff`,
  `EuclideanGeometry.isCupSeq_planarVertShear_iff`, `EuclideanGeometry.isCup_image_add_right_iff`,
  `EuclideanGeometry.isCup_image_planarAnisoScale_iff`,
  `EuclideanGeometry.isCup_image_planarVertShear_iff`.
* `EuclideanGeometry.HasCup`, `EuclideanGeometry.HasCap`, `EuclideanGeometry.IsCupCapFree`,
  `EuclideanGeometry.not_hasCup_three_iff_isCap`, `EuclideanGeometry.not_hasCap_three_iff_isCup`.
* `EuclideanGeometry.exists_isCupSeq_or_isCapSeq_of_last_eq_first`,
  `EuclideanGeometry.isPlanarGeneric_and_isCupCapFree_union_of_separated`,
  `EuclideanGeometry.exists_vadd_separated_of_isPlanarGeneric`,
  `EuclideanGeometry.hasCup_or_hasCap_of_card_ge`,
  `EuclideanGeometry.exists_isCupCapFree_card_eq`,
  `EuclideanGeometry.planarCupCapRamsey`, `EuclideanGeometry.planarCupCapRamsey_eq`.
* `EuclideanGeometry.cupWitness3`, `EuclideanGeometry.capWitness3`,
  `EuclideanGeometry.collinearGenericityWitness3`, `EuclideanGeometry.verticalGenericityWitness2`.

## References

* Gábor Damásdi, Zichao Dong, Manfred Scheucher, Ji Zeng, *Saturation results around the
  Erdős–Szekeres problem*, arXiv:2312.01223 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open scoped EuclideanSpace

section CupsAndCaps
@[simp]
theorem isCupSeq_add_right_iff {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2))
    (t : EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq (fun i ↦ p i + t) ↔ IsCupSeq p := by
  simp only [isCupSeq_iff, PiLp.add_apply, planarSlope_add_right]
  exact and_congr ⟨fun h _ _ hij ↦ lt_of_add_lt_add_right (a := t 0) (h hij),
    fun h _ _ hij ↦ add_lt_add_left (h hij) (t 0)⟩ Iff.rfl

@[simp]
theorem isCapSeq_add_right_iff {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2))
    (t : EuclideanSpace ℝ (Fin 2)) :
    IsCapSeq (fun i ↦ p i + t) ↔ IsCapSeq p := by
  rw [← isCupSeq_planarReflectY_comp_iff, ← isCupSeq_planarReflectY_comp_iff p]
  have hcomp : planarReflectY ∘ (fun i ↦ p i + t) =
      fun i ↦ (planarReflectY ∘ p) i + planarReflectY t := by
    ext i j; fin_cases j <;> simp; ring
  rw [hcomp, isCupSeq_add_right_iff]

@[simp]
theorem isCupSeq_planarAnisoScale_iff {k : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq (planarAnisoScale α β ∘ p) ↔ IsCupSeq p := by
  simp only [isCupSeq_iff, Function.comp_apply, planarAnisoScale_apply_zero,
    planarSlope_planarAnisoScale]
  refine and_congr
    ⟨fun h _ _ hij ↦ (mul_lt_mul_iff_right₀ hα).mp (h hij),
      fun h _ _ hij ↦ mul_lt_mul_of_pos_left (h hij) hα⟩
    ⟨fun h i hi ↦ (mul_lt_mul_iff_right₀ (div_pos hβ hα)).mp (h i hi),
      fun h i hi ↦ mul_lt_mul_of_pos_left (h i hi) (div_pos hβ hα)⟩

@[simp]
theorem isCapSeq_planarAnisoScale_iff {k : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCapSeq (planarAnisoScale α β ∘ p) ↔ IsCapSeq p := by
  rw [← isCupSeq_planarReflectY_comp_iff, ← isCupSeq_planarReflectY_comp_iff p]
  have hcomm : planarReflectY ∘ (planarAnisoScale α β ∘ p) =
      planarAnisoScale α β ∘ (planarReflectY ∘ p) := by
    ext i j; fin_cases j <;> simp
  rw [hcomm, isCupSeq_planarAnisoScale_iff hα hβ]

@[simp]
theorem isCupSeq_planarVertShear_iff {k : ℕ} (m : ℝ) (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq (planarVertShear m ∘ p) ↔ IsCupSeq p := by
  simp only [isCupSeq_iff, Function.comp_apply, planarVertShear_apply_zero]
  refine ⟨fun ⟨hm, hs⟩ ↦ ⟨hm, fun i hi ↦ ?_⟩, fun ⟨hm, hs⟩ ↦ ⟨hm, fun i hi ↦ ?_⟩⟩
  · have h1 := hs i hi
    rwa [planarSlope_planarVertShear m (hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).ne,
      planarSlope_planarVertShear m (hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1)))).ne,
      add_lt_add_iff_right] at h1
  · rw [planarSlope_planarVertShear m (hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).ne,
      planarSlope_planarVertShear m (hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1)))).ne,
      add_lt_add_iff_right]
    exact hs i hi

@[simp]
theorem isCapSeq_planarVertShear_iff {k : ℕ} (m : ℝ) (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCapSeq (planarVertShear m ∘ p) ↔ IsCapSeq p := by
  rw [← isCupSeq_planarReflectY_comp_iff, ← isCupSeq_planarReflectY_comp_iff p]
  have hcomm : planarReflectY ∘ (planarVertShear m ∘ p) =
      planarVertShear (-m) ∘ (planarReflectY ∘ p) := by
    ext i j; fin_cases j <;> simp; ring
  rw [hcomm, isCupSeq_planarVertShear_iff]

private lemma isCup_image_of_eqv {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgf : ∀ p, g (f p) = p)
    (hf : ∀ {k} (p : Fin k → EuclideanSpace ℝ (Fin 2)), IsCupSeq p → IsCupSeq (f ∘ p))
    (hg : ∀ {k} (p : Fin k → EuclideanSpace ℝ (Fin 2)), IsCupSeq p → IsCupSeq (g ∘ p))
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCup (C.image f) ↔ IsCup C := by
  have finj : Function.Injective f := fun a b h ↦ by
    have := congrArg g h; rwa [hgf, hgf] at this
  have hcard : (C.image f).card = C.card := Finset.card_image_of_injective C finj
  constructor
  · rintro ⟨q, hrange, hq⟩
    refine ⟨g ∘ q ∘ Fin.cast hcard.symm, ?_, (hg q hq).comp_orderEmbedding
      (Fin.castOrderIso hcard.symm).toOrderEmbedding⟩
    ext x; simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : q (Fin.cast hcard.symm i) ∈ (C.image f : Set _) :=
        hrange ▸ Set.mem_range_self _
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyf⟩; rw [← hyf, hgf]; exact hy
    · intro hx
      have hmem : f x ∈ (C.image f : Set _) := Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx)
      rw [← hrange] at hmem; rcases hmem with ⟨i, hi⟩
      exact ⟨Fin.cast hcard i, by simp [hi, hgf]⟩
  · rintro ⟨p, hrange, hp⟩
    refine ⟨f ∘ p ∘ Fin.cast hcard, ?_, (hf p hp).comp_orderEmbedding
      (Fin.castOrderIso hcard).toOrderEmbedding⟩
    ext x; simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p (Fin.cast hcard i), Finset.mem_coe.mp (hrange ▸ Set.mem_range_self _), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hmem : y ∈ (C : Set _) := hy; rw [← hrange] at hmem; rcases hmem with ⟨i, rfl⟩
      exact ⟨Fin.cast hcard.symm i, by simp⟩

theorem isCup_image_add_right_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (C : Finset (EuclideanSpace ℝ (Fin 2))) (t : EuclideanSpace ℝ (Fin 2)) :
    IsCup (C.image (· + t)) ↔ IsCup C :=
  isCup_image_of_eqv (f := (· + t)) (g := (· + (-t))) (fun p ↦ add_neg_cancel_right p t)
    (fun p hp ↦ (isCupSeq_add_right_iff p t).mpr hp)
    (fun p hp ↦ (isCupSeq_add_right_iff p (-t)).mpr hp) C

theorem isCap_image_add_right_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (C : Finset (EuclideanSpace ℝ (Fin 2))) (t : EuclideanSpace ℝ (Fin 2)) :
    IsCap (C.image (· + t)) ↔ IsCap C := by
  rw [← isCup_image_planarReflectY_iff, ← isCup_image_planarReflectY_iff C]
  have himg : (C.image (· + t)).image planarReflectY =
      (C.image planarReflectY).image (· + planarReflectY t) := by
    ext x; simp only [Finset.mem_image]
    refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨planarReflectY z, ⟨z, hz, rfl⟩,
        by rw [← hy, ext_fin_two]; simp; ring⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨z + t, ⟨z, hz, rfl⟩,
        by rw [← hy, ext_fin_two]; simp; ring⟩⟩
  rw [himg, isCup_image_add_right_iff]

@[simp] theorem isCup_image_planarAnisoScale_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCup (C.image (planarAnisoScale α β)) ↔ IsCup C :=
  isCup_image_of_eqv (fun p ↦ ext_fin_two.mpr ⟨by simp [hα.ne'], by simp [hβ.ne']⟩)
    (fun p hp ↦ (isCupSeq_planarAnisoScale_iff hα hβ p).mpr hp)
    (fun p hp ↦ (isCupSeq_planarAnisoScale_iff (inv_pos.mpr hα) (inv_pos.mpr hβ) p).mpr hp) C

@[simp] theorem isCap_image_planarAnisoScale_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCap (C.image (planarAnisoScale α β)) ↔ IsCap C := by
  rw [← isCup_image_planarReflectY_iff, ← isCup_image_planarReflectY_iff C]
  have himg : (C.image (planarAnisoScale α β)).image planarReflectY =
      (C.image planarReflectY).image (planarAnisoScale α β) := by
    ext x; simp only [Finset.mem_image]
    refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨planarReflectY z, ⟨z, hz, rfl⟩,
        by rw [← hy, ext_fin_two]; simp⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨planarAnisoScale α β z, ⟨z, hz, rfl⟩,
        by rw [← hy, ext_fin_two]; simp⟩⟩
  rw [himg, isCup_image_planarAnisoScale_iff hα hβ]

@[simp] theorem isCup_image_planarVertShear_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (m : ℝ) (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCup (C.image (planarVertShear m)) ↔ IsCup C :=
  isCup_image_of_eqv (fun p ↦ ext_fin_two.mpr ⟨by simp, by simp⟩)
    (fun p hp ↦ (isCupSeq_planarVertShear_iff m p).mpr hp)
    (fun p hp ↦ (isCupSeq_planarVertShear_iff (-m) p).mpr hp) C

@[simp] theorem isCap_image_planarVertShear_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (m : ℝ) (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCap (C.image (planarVertShear m)) ↔ IsCap C := by
  rw [← isCup_image_planarReflectY_iff, ← isCup_image_planarReflectY_iff C]
  have himg : (C.image (planarVertShear m)).image planarReflectY =
      (C.image planarReflectY).image (planarVertShear (-m)) := by
    ext x; simp only [Finset.mem_image]
    refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨planarReflectY z, ⟨z, hz, rfl⟩,
        by rw [← hy, ext_fin_two]; simp; ring⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨planarVertShear m z, ⟨z, hz, rfl⟩,
        by rw [← hy, ext_fin_two]; simp; ring⟩⟩
  rw [himg, isCup_image_planarVertShear_iff]

/-- A subset $S \subseteq \mathbb{R}^2$ **contains a $k$-cup**. -/
@[expose] def HasCup (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Prop :=
  ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), (C : Set _) ⊆ S ∧ C.card = k ∧ IsCup C

theorem hasCup_def (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    HasCup S k =
      ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), (C : Set _) ⊆ S ∧ C.card = k ∧ IsCup C := rfl

@[grind =]
theorem hasCup_iff {S : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} :
    HasCup S k ↔
      ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), (C : Set _) ⊆ S ∧ C.card = k ∧ IsCup C := Iff.rfl

/-- A subset $S \subseteq \mathbb{R}^2$ **contains an $\ell$-cap**. -/
@[expose] def HasCap (S : Set (EuclideanSpace ℝ (Fin 2))) (l : ℕ) : Prop :=
  ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), (C : Set _) ⊆ S ∧ C.card = l ∧ IsCap C

theorem hasCap_def (S : Set (EuclideanSpace ℝ (Fin 2))) (l : ℕ) :
    HasCap S l =
      ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), (C : Set _) ⊆ S ∧ C.card = l ∧ IsCap C := rfl

@[grind =]
theorem hasCap_iff {S : Set (EuclideanSpace ℝ (Fin 2))} {l : ℕ} :
    HasCap S l ↔
      ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), (C : Set _) ⊆ S ∧ C.card = l ∧ IsCap C := Iff.rfl

theorem hasCup_iff_exists_isCupSeq {S : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} :
    HasCup S k ↔ ∃ p : Fin k → EuclideanSpace ℝ (Fin 2), Set.range p ⊆ S ∧ IsCupSeq p := by
  classical
  constructor
  · rintro ⟨C, hCS, hcard, p, hrange, hp⟩
    refine ⟨p ∘ Fin.cast hcard.symm, ?_,
      hp.comp_orderEmbedding (Fin.castOrderIso hcard.symm).toOrderEmbedding⟩
    rintro _ ⟨i, rfl⟩; exact hCS (hrange ▸ Set.mem_range_self _)
  · rintro ⟨p, hpS, hp⟩
    refine ⟨Finset.univ.image p, ?_, ?_, hp.isCup_image⟩
    · intro x hx; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx; exact hpS hx
    · rw [Finset.card_image_of_injective _ hp.injective, Finset.card_fin]

theorem hasCap_iff_exists_isCapSeq {S : Set (EuclideanSpace ℝ (Fin 2))} {l : ℕ} :
    HasCap S l ↔ ∃ p : Fin l → EuclideanSpace ℝ (Fin 2), Set.range p ⊆ S ∧ IsCapSeq p := by
  classical
  constructor
  · rintro ⟨C, hCS, hcard, p, hrange, hp⟩
    refine ⟨p ∘ Fin.cast hcard.symm, ?_,
      hp.comp_orderEmbedding (Fin.castOrderIso hcard.symm).toOrderEmbedding⟩
    rintro _ ⟨i, rfl⟩; exact hCS (hrange ▸ Set.mem_range_self _)
  · rintro ⟨p, hpS, hp⟩
    refine ⟨Finset.univ.image p, ?_, ?_, hp.isCap_image⟩
    · intro x hx; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx; exact hpS hx
    · rw [Finset.card_image_of_injective _ hp.injective, Finset.card_fin]

theorem HasCup.mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (h : HasCup S₁ k)
    (hsub : S₁ ⊆ S₂) : HasCup S₂ k := by
  rcases h with ⟨C, hCS, hcard, hcup⟩; exact ⟨C, hCS.trans hsub, hcard, hcup⟩

theorem HasCap.mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {l : ℕ} (h : HasCap S₁ l)
    (hsub : S₁ ⊆ S₂) : HasCap S₂ l := by
  rcases h with ⟨C, hCS, hcard, hcap⟩; exact ⟨C, hCS.trans hsub, hcard, hcap⟩

theorem HasCup.anti_length {S : Set (EuclideanSpace ℝ (Fin 2))} {k₁ k₂ : ℕ}
    (h : HasCup S k₂) (hle : k₁ ≤ k₂) : HasCup S k₁ := by
  rcases hasCup_iff_exists_isCupSeq.mp h with ⟨p, hpS, hp⟩
  refine hasCup_iff_exists_isCupSeq.mpr ⟨p ∘ Fin.castLE hle, ?_,
    hp.comp_orderEmbedding (Fin.castLEOrderEmb hle)⟩
  rintro _ ⟨i, rfl⟩; exact hpS (Set.mem_range_self _)

theorem HasCap.anti_length {S : Set (EuclideanSpace ℝ (Fin 2))} {l₁ l₂ : ℕ}
    (h : HasCap S l₂) (hle : l₁ ≤ l₂) : HasCap S l₁ := by
  rcases hasCap_iff_exists_isCapSeq.mp h with ⟨p, hpS, hp⟩
  refine hasCap_iff_exists_isCapSeq.mpr ⟨p ∘ Fin.castLE hle, ?_,
    hp.comp_orderEmbedding (Fin.castLEOrderEmb hle)⟩
  rintro _ ⟨i, rfl⟩; exact hpS (Set.mem_range_self _)

/-- A planar point set $S \subseteq \mathbb{R}^2$ is **$(k, \ell)$-cup-cap-free** if it contains
neither a $k$-cup nor an $\ell$-cap. -/
@[expose] def IsCupCapFree (S : Set (EuclideanSpace ℝ (Fin 2))) (k l : ℕ) : Prop :=
  ¬ HasCup S k ∧ ¬ HasCap S l

theorem isCupCapFree_def (S : Set (EuclideanSpace ℝ (Fin 2))) (k l : ℕ) :
    IsCupCapFree S k l = (¬ HasCup S k ∧ ¬ HasCap S l) := rfl

@[grind =]
theorem isCupCapFree_iff {S : Set (EuclideanSpace ℝ (Fin 2))} {k l : ℕ} :
    IsCupCapFree S k l ↔ ¬ HasCup S k ∧ ¬ HasCap S l := Iff.rfl

theorem IsCupCapFree.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {k l : ℕ}
    (h : IsCupCapFree S₂ k l) (hsub : S₁ ⊆ S₂) : IsCupCapFree S₁ k l :=
  ⟨fun hc ↦ h.1 (hc.mono hsub), fun hc ↦ h.2 (hc.mono hsub)⟩

@[simp] theorem hasCup_image_planarReflectY_iff (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    HasCup (planarReflectY '' S) k ↔ HasCap S k := by
  classical
  constructor
  · rintro ⟨C, hCS, hcard, hcup⟩
    refine ⟨C.image planarReflectY, ?_, ?_, (isCap_image_planarReflectY_iff C).mpr hcup⟩
    · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
      rcases hCS hy with ⟨z, hz, hyz⟩; simpa [← hyz] using hz
    · rw [Finset.card_image_of_injective _ planarReflectY_injective, hcard]
  · rintro ⟨C, hCS, hcard, hcap⟩
    refine ⟨C.image planarReflectY, ?_, ?_, (isCup_image_planarReflectY_iff C).mpr hcap⟩
    · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
      exact Set.mem_image_of_mem _ (hCS hy)
    · rw [Finset.card_image_of_injective _ planarReflectY_injective, hcard]

@[simp] theorem hasCap_image_planarReflectY_iff (S : Set (EuclideanSpace ℝ (Fin 2))) (l : ℕ) :
    HasCap (planarReflectY '' S) l ↔ HasCup S l := by
  have h := hasCup_image_planarReflectY_iff (planarReflectY '' S) l
  rw [Set.image_image, show (fun p ↦ planarReflectY (planarReflectY p)) = id from
    funext planarReflectY_involutive, Set.image_id] at h
  exact h.symm

@[simp] theorem isCupCapFree_image_planarReflectY_iff (S : Set (EuclideanSpace ℝ (Fin 2)))
    (k l : ℕ) :
    IsCupCapFree (planarReflectY '' S) k l ↔ IsCupCapFree S l k := by
  simp only [isCupCapFree_iff, hasCup_image_planarReflectY_iff, hasCap_image_planarReflectY_iff,
    and_comm]

/-- A finite planar generic set `P` contains no $3$-cup iff `P` is itself a cap. -/
theorem not_hasCup_three_iff_isCap {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ HasCup (P : Set (EuclideanSpace ℝ (Fin 2))) 3 ↔ IsCap P := by
  classical
  constructor
  · intro hno
    obtain ⟨p, hrange, hmono⟩ := exists_strictMono_fst_range_eq P hP
    refine ⟨p, hrange, hmono, fun i hi ↦ ?_⟩
    have hi0 : (⟨i, by omega⟩ : Fin P.card) < ⟨i + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)
    have hi1 : (⟨i + 1, by omega⟩ : Fin P.card) < ⟨i + 2, hi⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1))
    have harea : stdPlaneOrientation.areaForm (p ⟨i + 1, by omega⟩ - p ⟨i, by omega⟩)
        (p ⟨i + 2, hi⟩ - p ⟨i, by omega⟩) ≠ 0 :=
      hP.areaForm_ne_zero (hrange ▸ Set.mem_range_self _) (hrange ▸ Set.mem_range_self _)
        (hrange ▸ Set.mem_range_self _)
        (fun h ↦ hi0.ne (hmono.injective (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)))
        (fun h ↦ (hi0.trans hi1).ne
          (hmono.injective (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)))
        (fun h ↦ hi1.ne (hmono.injective (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)))
    have hsne : planarSlope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) ≠
        planarSlope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, hi⟩) := by
      intro heq
      have hzero := areaForm_eq_mul_planarSlope_sub (hmono hi0).ne (hmono hi1).ne
      rw [← heq, sub_self, mul_zero] at hzero; exact harea hzero
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · exfalso; apply hno
      refine hasCup_iff_exists_isCupSeq.mpr
        ⟨![p ⟨i, by omega⟩, p ⟨i + 1, by omega⟩, p ⟨i + 2, hi⟩], ?_, ?_⟩
      · rintro _ ⟨j, rfl⟩; fin_cases j <;> exact hrange ▸ Set.mem_range_self _
      · refine ⟨fun a b hab ↦ ?_, fun r hr ↦ ?_⟩
        · fin_cases a <;> fin_cases b <;> simp_all [hmono hi0, hmono hi1, hmono (hi0.trans hi1)]
        · have hr0 : r = 0 := by omega
          subst hr0; exact hlt
    · exact hgt
  · rintro hcap ⟨C, hCP, hcard, hcup⟩
    exact not_isCap_of_isCup_of_three_le hcup (hcap.subset (Finset.coe_subset.mp hCP)) (by omega)

/-- A finite planar generic set `P` contains no $3$-cap iff `P` is itself a cup. -/
theorem not_hasCap_three_iff_isCup {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ HasCap (P : Set (EuclideanSpace ℝ (Fin 2))) 3 ↔ IsCup P := by
  have h := not_hasCup_three_iff_isCap (P := P.image planarReflectY)
    (by rw [Finset.coe_image, isPlanarGeneric_image_planarReflectY]; exact hP)
  rwa [Finset.coe_image, hasCup_image_planarReflectY_iff, isCap_image_planarReflectY_iff] at h

end CupsAndCaps

/-! ### Second Erdős–Szekeres Theorem on Cups vs. Caps -/

section ErdosSzekeresCupsCaps

/-- **Shared-endpoint extension dichotomy**: if a $k$-cup `p` ($k \ge 2$) and an $\ell$-cap `q`
($\ell \ge 2$) satisfy `p ⟨k - 1, _⟩ = q 0` and `{p ⟨k - 2, _⟩, q 0, q 1}` has nonzero oriented
area form, then either appending `q 1` to `p` gives a $(k + 1)$-cup or prepending `p ⟨k - 2, _⟩`
to `q` gives an $(\ell + 1)$-cap. -/
theorem exists_isCupSeq_or_isCapSeq_of_last_eq_first {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q) (heq : p ⟨k - 1, by omega⟩ = q ⟨0, by omega⟩)
    (harea : stdPlaneOrientation.areaForm
      (q ⟨0, by omega⟩ - p ⟨k - 2, by omega⟩)
      (q ⟨1, by omega⟩ - p ⟨k - 2, by omega⟩) ≠ 0) :
    (∃ p' : Fin (k + 1) → EuclideanSpace ℝ (Fin 2),
      Set.range p' = Set.range p ∪ {q ⟨1, by omega⟩} ∧ IsCupSeq p') ∨
    (∃ q' : Fin (l + 1) → EuclideanSpace ℝ (Fin 2),
      Set.range q' = {p ⟨k - 2, by omega⟩} ∪ Set.range q ∧ IsCapSeq q') := by
  have hx1 : (p ⟨k - 2, by omega⟩) 0 < (q ⟨0, by omega⟩) 0 := by
    rw [← heq]; exact hp.1 (Fin.mk_lt_mk.mpr (by omega))
  have hx2 : (q ⟨0, by omega⟩) 0 < (q ⟨1, by omega⟩) 0 := hq.1 (Fin.mk_lt_mk.mpr (by omega))
  have hsne : planarSlope (p ⟨k - 2, by omega⟩) (q ⟨0, by omega⟩) ≠
      planarSlope (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) := by
    intro hs; have hzero := areaForm_eq_mul_planarSlope_sub hx1.ne hx2.ne
    rw [← hs, sub_self, mul_zero] at hzero; exact harea hzero
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · left
    let p' : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if hi : i.val < k then p ⟨i.val, hi⟩ else q ⟨1, by omega⟩
    refine ⟨p', ?_, fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
    · ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, p']
      refine ⟨fun ⟨i, hi⟩ ↦ by split_ifs at hi <;> [exact Or.inl ⟨_, hi⟩; exact Or.inr hi.symm],
        fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, by simp [hi]⟩)
          (fun h ↦ ⟨⟨k, by omega⟩, by simp [h]⟩)⟩
    · dsimp [p']; split_ifs with hi hj hj
      · exact hp.1 (Fin.mk_lt_mk.mpr hij)
      · exact (hp.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt hi))).trans_lt
          (by rw [heq]; exact hx2)
      · exfalso; have : i.val < j.val := hij; omega
      · exfalso; have : i.val < j.val := hij; omega
    · dsimp [p']
      by_cases hi2 : i + 2 < k
      · rw [dite_eq_left_of_eq_true (eq_true (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true hi2)]
        exact hp.2 i hi2
      · have hik1 : i + 1 = k - 1 := by omega
        have hik0 : i = k - 2 := by omega
        rw [dite_eq_left_of_eq_true (eq_true (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega)),
          dite_eq_right_of_eq_false (eq_false (by omega))]
        have h1 : p ⟨i, by omega⟩ = p ⟨k - 2, by omega⟩ := congrArg p (Fin.ext hik0)
        have h2 : p ⟨i + 1, by omega⟩ = q ⟨0, by omega⟩ :=
          (congrArg p (Fin.ext hik1)).trans heq
        rw [h1, h2]; exact hlt
  · right
    let q' : Fin (l + 1) → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if hi : i.val = 0 then p ⟨k - 2, by omega⟩ else q ⟨i.val - 1, by omega⟩
    refine ⟨q', ?_, fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
    · ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, q']
      refine ⟨fun ⟨i, hi⟩ ↦ by split_ifs at hi <;> [exact Or.inl hi.symm; exact Or.inr ⟨_, hi⟩],
        fun h ↦ h.elim (fun h ↦ ⟨0, by simp [h]⟩)
          (fun ⟨i, hi⟩ ↦ ⟨⟨i.val + 1, by omega⟩, by simp [hi]⟩)⟩
    · dsimp [q']; split_ifs with hi hj hj
      · exfalso; have : i.val < j.val := hij; omega
      · exact hx1.trans_le (hq.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
      · exfalso; have : i.val < j.val := hij; omega
      · exact hq.1 (Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega))
    · dsimp [q']
      by_cases hi0 : i = 0
      · subst hi0; simp [hgt]
      · have hq' := hq.2 (i - 1) (by omega)
        have h0' : (⟨(i - 1) + 1, by omega⟩ : Fin l) = ⟨i, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h1' : (⟨(i - 1) + 2, by omega⟩ : Fin l) = ⟨i + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h0', h1'] at hq'
        have hq0 : q' ⟨i, by omega⟩ = q ⟨i - 1, by omega⟩ :=
          dite_eq_right_of_eq_false (eq_false (by dsimp; omega))
        have hq1 : q' ⟨i + 1, by omega⟩ = q ⟨i, by omega⟩ := by
          rw [show q' ⟨i + 1, by omega⟩ = q ⟨(i + 1) - 1, by omega⟩ from
            dite_eq_right_of_eq_false (eq_false (by dsimp; omega))]
          exact congrArg q (Fin.ext (Nat.add_sub_cancel i 1))
        have hq2 : q' ⟨i + 2, hi⟩ = q ⟨i + 1, by omega⟩ := by
          rw [show q' ⟨i + 2, hi⟩ = q ⟨(i + 2) - 1, by omega⟩ from
            dite_eq_right_of_eq_false (eq_false (by dsimp; omega))]
          exact congrArg q (Fin.ext (Nat.add_sub_cancel (i + 1) 1))
        change planarSlope (q' ⟨i + 1, by omega⟩) (q' ⟨i + 2, hi⟩) <
          planarSlope (q' ⟨i, by omega⟩) (q' ⟨i + 1, by omega⟩)
        rw [hq0, hq1, hq2]; exact hq'

/-- **Erdős–Szekeres Cups-vs-Caps Upper Bound (1935)**: for all `2 ≤ k` and `2 ≤ l`, any
planar generic finset `P` of cardinality `≥ (k + l - 4).choose (k - 2) + 1` contains either a
`k`-cup or an `l`-cap. -/
theorem hasCup_or_hasCap_of_card_ge :
    ∀ (s k l : ℕ), 2 ≤ k → 2 ≤ l → k + l = s →
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) →
        (k + l - 4).choose (k - 2) + 1 ≤ P.card →
        HasCup (P : Set (EuclideanSpace ℝ (Fin 2))) k ∨
          HasCap (P : Set (EuclideanSpace ℝ (Fin 2))) l := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l hk hl hkl P hP hcard
    rcases eq_or_lt_of_le hk with rfl | hk3
    · left
      have h2 : 2 ≤ P.card := by simpa using hcard
      obtain ⟨p, hps, q, hqs, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
      classical
      refine ⟨{p, q}, ?_, Finset.card_pair hpq, isCup_pair_of_fst_ne (hP.fst_ne hps hqs hpq)⟩
      intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · rcases eq_or_lt_of_le hl with rfl | hl3
      · right
        have h2 : 2 ≤ P.card := by
          have : (k + 2 - 4).choose (k - 2) = 1 := by
            have : k + 2 - 4 = k - 2 := by omega
            rw [this, Nat.choose_self]
          omega
        obtain ⟨p, hps, q, hqs, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
        classical
        refine ⟨{p, q}, ?_, Finset.card_pair hpq, isCap_pair_of_fst_ne (hP.fst_ne hps hqs hpq)⟩
        intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      · classical
        let E : Finset (EuclideanSpace ℝ (Fin 2)) := P.filter fun x ↦
          ∃ p : Fin (k - 1) → EuclideanSpace ℝ (Fin 2),
            Set.range p ⊆ (P : Set _) ∧ IsCupSeq p ∧ p ⟨k - 2, by omega⟩ = x
        let R : Finset (EuclideanSpace ℝ (Fin 2)) := P \ E
        have hsum : R.card + E.card = P.card := Finset.card_sdiff_add_card_inter P E ▸ by
          rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ P)]
        have hchoose : (k + l - 4).choose (k - 2) =
            ((k - 1) + l - 4).choose ((k - 1) - 2) + (k + (l - 1) - 4).choose (k - 2) := by
          have ha : k + l - 4 = (k + l - 5) + 1 := by omega
          have hb : k - 2 = (k - 3) + 1 := by omega
          have hc : (k - 1) + l - 4 = k + l - 5 := by omega
          have hd : (k - 1) - 2 = k - 3 := by omega
          have he : k + (l - 1) - 4 = k + l - 5 := by omega
          rw [ha, hb, Nat.choose_succ_succ, hc, hd, he]
        have hsplit : ((k - 1) + l - 4).choose ((k - 1) - 2) + 1 ≤ R.card ∨
            (k + (l - 1) - 4).choose (k - 2) + 1 ≤ E.card := by omega
        rcases hsplit with hR_card | hE_card
        · have hR_sub : (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set _) :=
            Finset.coe_subset.mpr Finset.sdiff_subset
          rcases ih (k - 1 + l) (by omega) (k - 1) l (by omega) hl rfl R
              (hP.subset hR_sub) hR_card with hR_cup | hR_cap
          · exfalso
            rcases hasCup_iff_exists_isCupSeq.mp hR_cup with ⟨p, hpR, hp⟩
            have hlast_R : p ⟨k - 2, by omega⟩ ∈ R := by simpa using hpR (Set.mem_range_self _)
            exact (Finset.mem_sdiff.mp hlast_R).2
              (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hlast_R, p, hpR.trans hR_sub, hp, rfl⟩)
          · exact Or.inr (hR_cap.mono hR_sub)
        · have hE_sub : (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set _) :=
            Finset.coe_subset.mpr (Finset.filter_subset _ P)
          rcases ih (k + (l - 1)) (by omega) k (l - 1) hk (by omega) rfl E
              (hP.subset hE_sub) hE_card with hE_cup | hE_cap
          · exact Or.inl (hE_cup.mono hE_sub)
          · rcases hasCap_iff_exists_isCapSeq.mp hE_cap with ⟨q, hqE, hq⟩
            have hq0_E : q ⟨0, by omega⟩ ∈ E := by simpa using hqE (Set.mem_range_self _)
            obtain ⟨p, hpP, hp, heq⟩ := (Finset.mem_filter.mp hq0_E).2
            have hp_k2 : p ⟨k - 1 - 2, by omega⟩ ∈ (P : Set _) := hpP (Set.mem_range_self _)
            have hq0_P : q ⟨0, by omega⟩ ∈ (P : Set _) := hE_sub hq0_E
            have hq1_P : q ⟨1, by omega⟩ ∈ (P : Set _) := hE_sub (hqE (Set.mem_range_self _))
            have heq' : p ⟨k - 1 - 1, by omega⟩ = q ⟨0, by omega⟩ := by
              simpa [show k - 1 - 1 = k - 2 by omega] using heq
            have hx01 : (p ⟨k - 1 - 2, by omega⟩) 0 < (q ⟨0, by omega⟩) 0 := by
              rw [← heq']; exact hp.1 (Fin.mk_lt_mk.mpr (by omega))
            have hx12 : (q ⟨0, by omega⟩) 0 < (q ⟨1, by omega⟩) 0 :=
              hq.1 (Fin.mk_lt_mk.mpr (by omega))
            have hne01 : p ⟨k - 1 - 2, by omega⟩ ≠ q ⟨0, by omega⟩ := fun h ↦
              hx01.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
            have hne02 : p ⟨k - 1 - 2, by omega⟩ ≠ q ⟨1, by omega⟩ := fun h ↦
              (hx01.trans hx12).ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
            have hne12 : q ⟨0, by omega⟩ ≠ q ⟨1, by omega⟩ := fun h ↦
              hx12.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
            have harea := hP.areaForm_ne_zero hp_k2 hq0_P hq1_P hne01 hne02 hne12
            rcases exists_isCupSeq_or_isCapSeq_of_last_eq_first (by omega) (by omega)
                hp hq heq' harea with ⟨p', hp'range, hp'⟩ | ⟨q', hq'range, hq'⟩
            · left
              have hk' : k - 1 + 1 = k := by omega
              refine hasCup_iff_exists_isCupSeq.mpr ⟨p' ∘ Fin.cast hk'.symm, ?_,
                hp'.comp_orderEmbedding (Fin.castOrderIso hk'.symm).toOrderEmbedding⟩
              rintro _ ⟨i, rfl⟩
              have hm : p' (Fin.cast hk'.symm i) ∈ Set.range p ∪ {q ⟨1, by omega⟩} :=
                hp'range ▸ Set.mem_range_self _
              rcases hm with h | h
              · exact hpP h
              · change p' (Fin.cast hk'.symm i) ∈ (P : Set _)
                rw [Set.mem_singleton_iff.mp h]; exact hq1_P
            · right
              have hl' : l - 1 + 1 = l := by omega
              refine hasCap_iff_exists_isCapSeq.mpr ⟨q' ∘ Fin.cast hl'.symm, ?_,
                hq'.comp_orderEmbedding (Fin.castOrderIso hl'.symm).toOrderEmbedding⟩
              rintro _ ⟨i, rfl⟩
              have hm : q' (Fin.cast hl'.symm i) ∈ {p ⟨k - 1 - 2, by omega⟩} ∪ Set.range q :=
                hq'range ▸ Set.mem_range_self _
              rcases hm with h | h
              · change q' (Fin.cast hl'.symm i) ∈ (P : Set _)
                rw [Set.mem_singleton_iff.mp h]; exact hp_k2
              · exact hE_sub (hqE h)

/-- **Separated-union gluing lemma**: if `A, B` are planar generic finsets that are
`(k - 1, l)`- and `(k, l - 1)`-cup-cap-free ($k, l \ge 3$), all points of `A` lie strictly left
of all points of `B`, every point of `B` lies strictly above every line spanned by `A`, and every
point of `A` lies strictly below every line spanned by `B`, then `A ∪ B` is planar generic of
cardinality `A.card + B.card` and `(k, l)`-cup-cap-free. -/
theorem isPlanarGeneric_and_isCupCapFree_union_of_separated
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsPlanarGeneric (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hB : IsPlanarGeneric (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hA_free : IsCupCapFree (A : Set (EuclideanSpace ℝ (Fin 2))) (k - 1) l)
    (hB_free : IsCupCapFree (B : Set (EuclideanSpace ℝ (Fin 2))) k (l - 1))
    (hsepX : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0)
    (hB_above : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ∀ b ∈ B, StrictAboveLine a₁ a₂ b)
    (hA_below : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∀ a ∈ A, StrictBelowLine b₁ b₂ a) :
    IsPlanarGeneric ((A ∪ B : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (A ∪ B).card = A.card + B.card ∧
      IsCupCapFree ((A ∪ B : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) k l := by
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ (hsepX x hxA x hxB).ne rfl
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hgen : IsPlanarGeneric ((A ∪ B : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
    refine ⟨?_, fun p hp q hq h0 ↦ ?_⟩
    · intro p hp q hq r hr hpq hpr hqr
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hp hq hr
      have hAB : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ∀ b ∈ B,
          stdPlaneOrientation.areaForm (a₂ - a₁) (b - a₁) ≠ 0 := by
        intro a₁ ha₁ a₂ ha₂ hne b hb
        rcases lt_or_gt_of_ne (hA.fst_ne ha₁ ha₂ hne) with hlt | hgt
        · exact ((strictAboveLine_iff_areaForm_pos hlt).mp (hB_above a₁ ha₁ a₂ ha₂ hne b hb)).ne'
        · have h := (strictAboveLine_iff_areaForm_pos hgt).mp
            (hB_above a₂ ha₂ a₁ ha₁ hne.symm b hb)
          have hid : stdPlaneOrientation.areaForm (a₂ - a₁) (b - a₁) =
              -stdPlaneOrientation.areaForm (a₁ - a₂) (b - a₂) := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
          rw [hid, neg_ne_zero]; exact h.ne'
      have hBA : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∀ a ∈ A,
          stdPlaneOrientation.areaForm (b₂ - b₁) (a - b₁) ≠ 0 := by
        intro b₁ hb₁ b₂ hb₂ hne a ha
        rcases lt_or_gt_of_ne (hB.fst_ne hb₁ hb₂ hne) with hlt | hgt
        · exact ((strictBelowLine_iff_areaForm_neg hlt).mp (hA_below b₁ hb₁ b₂ hb₂ hne a ha)).ne
        · have h := (strictBelowLine_iff_areaForm_neg hgt).mp
            (hA_below b₂ hb₂ b₁ hb₁ hne.symm a ha)
          have hid : stdPlaneOrientation.areaForm (b₂ - b₁) (a - b₁) =
              -stdPlaneOrientation.areaForm (b₁ - b₂) (a - b₂) := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
          rw [hid, neg_ne_zero]; exact h.ne
      have hcyc : ∀ x y z : EuclideanSpace ℝ (Fin 2),
          stdPlaneOrientation.areaForm (y - x) (z - x) =
            stdPlaneOrientation.areaForm (z - y) (x - y) := fun x y z ↦ by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      have hswap : ∀ u v : EuclideanSpace ℝ (Fin 2),
          stdPlaneOrientation.areaForm u v ≠ 0 ↔
            stdPlaneOrientation.areaForm v u ≠ 0 := fun u v ↦ by
        rw [stdPlaneOrientation.areaForm_swap, neg_ne_zero]
      rcases hp with hpA | hpB <;> rcases hq with hqA | hqB <;> rcases hr with hrA | hrB
      · exact hA.areaForm_ne_zero hpA hqA hrA hpq hpr hqr
      · exact hAB p hpA q hqA hpq r hrB
      · rw [hswap]; exact hAB p hpA r hrA hpr q hqB
      · rw [hcyc p q r]; exact hBA q hqB r hrB hqr p hpA
      · rw [hcyc p q r]; exact hAB q hqA r hrA hqr p hpB
      · rw [hcyc p q r, hcyc q r p]; exact hBA r hrB p hpB hpr.symm q hqA
      · rw [hcyc p q r, hswap]; exact hBA q hqB p hpB hpq.symm r hrA
      · exact hB.areaForm_ne_zero hpB hqB hrB hpq hpr hqr
    · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hp hq
      rcases hp with hpA | hpB <;> rcases hq with hqA | hqB
      · exact hA.2 hpA hqA h0
      · exact absurd h0 (hsepX p hpA q hqB).ne
      · exact absurd h0.symm (hsepX q hqA p hpB).ne
      · exact hB.2 hpB hqB h0
  refine ⟨hgen, hcard, ?_, ?_⟩
  · intro hcup
    rcases hasCup_iff_exists_isCupSeq.mp hcup with ⟨p, hpAB, hp⟩
    have hp0_mem : p ⟨0, by omega⟩ ∈ A ∨ p ⟨0, by omega⟩ ∈ B := by
      simpa using hpAB (Set.mem_range_self _)
    rcases hp0_mem with hp0A | hp0B
    · have hp_rest : ∀ i : Fin (k - 1), p ⟨i.val, by omega⟩ ∈ A := by
        intro i
        have hi_mem : p ⟨i.val, by omega⟩ ∈ A ∨ p ⟨i.val, by omega⟩ ∈ B := by
          simpa using hpAB (Set.mem_range_self _)
        rcases hi_mem with h | hB0
        · exact h
        · exfalso
          have hilk : (⟨i.val, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ :=
            Fin.mk_lt_mk.mpr (by have := i.isLt; omega)
          have h0i : (⟨0, by omega⟩ : Fin k) < ⟨i.val, by omega⟩ := by
            by_contra hle
            have hi0 : i.val = 0 := by
              have : ¬ (0 : ℕ) < i.val := by simpa [Fin.lt_def] using hle
              omega
            have heq0 : p ⟨i.val, by omega⟩ = p ⟨0, by omega⟩ := by simp [hi0]
            rw [heq0] at hB0; exact (hsepX _ hp0A _ hB0).ne rfl
          have hb₂_mem : p ⟨k - 1, by omega⟩ ∈ B := by
            have hb₂AB : p ⟨k - 1, by omega⟩ ∈ A ∨ p ⟨k - 1, by omega⟩ ∈ B := by
              simpa using hpAB (Set.mem_range_self _)
            rcases hb₂AB with hb₂A | hb₂B
            · exfalso; exact (hsepX _ hb₂A _ hB0).not_gt (hp.1 hilk)
            · exact hb₂B
          have habove := hp.strictAboveLine_left h0i hilk
          have hbelow := hA_below (p ⟨i.val, by omega⟩) hB0 (p ⟨k - 1, by omega⟩) hb₂_mem
            (hp.injective.ne hilk.ne) (p ⟨0, by omega⟩) hp0A
          exact habove.2.not_gt hbelow.2
      apply hA_free.1
      refine hasCup_iff_exists_isCupSeq.mpr ⟨p ∘ Fin.castLE (by omega : k - 1 ≤ k), ?_,
        hp.comp_orderEmbedding (Fin.castLEOrderEmb (by omega : k - 1 ≤ k))⟩
      rintro _ ⟨i, rfl⟩; exact hp_rest i
    · have hpB : Set.range p ⊆ (B : Set _) := by
        rintro _ ⟨i, rfl⟩
        have hi_mem : p i ∈ A ∨ p i ∈ B := by simpa using hpAB (Set.mem_range_self _)
        rcases hi_mem with hA0 | hB0
        · exfalso
          exact (hsepX (p i) hA0 (p ⟨0, by omega⟩) hp0B).not_ge
            (hp.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val)))
        · exact hB0
      exact hB_free.1 (hasCup_iff_exists_isCupSeq.mpr ⟨p, hpB, hp⟩)
  · intro hcap
    rcases hasCap_iff_exists_isCapSeq.mp hcap with ⟨q, hqAB, hq⟩
    have hq_last_mem : q ⟨l - 1, by omega⟩ ∈ A ∨ q ⟨l - 1, by omega⟩ ∈ B := by
      simpa using hqAB (Set.mem_range_self _)
    rcases hq_last_mem with hq_last_A | hq_last_B
    · have hqA : Set.range q ⊆ (A : Set _) := by
        rintro _ ⟨i, rfl⟩
        have hi_mem : q i ∈ A ∨ q i ∈ B := by simpa using hqAB (Set.mem_range_self _)
        rcases hi_mem with hA0 | hB0
        · exact hA0
        · exfalso
          have hle : i ≤ ⟨l - 1, by omega⟩ := Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt i.isLt)
          exact (hsepX (q ⟨l - 1, by omega⟩) hq_last_A (q i) hB0).not_ge (hq.1.monotone hle)
      exact hA_free.2 (hasCap_iff_exists_isCapSeq.mpr ⟨q, hqA, hq⟩)
    · have hq_rest : ∀ i : Fin (l - 1), q ⟨i.val + 1, by omega⟩ ∈ B := by
        intro i
        have hi_mem : q ⟨i.val + 1, by omega⟩ ∈ A ∨ q ⟨i.val + 1, by omega⟩ ∈ B := by
          simpa using hqAB (Set.mem_range_self _)
        rcases hi_mem with hA0 | hB0
        · exfalso
          have h0lt : (⟨0, by omega⟩ : Fin l) < ⟨i.val + 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
          have hlt_last : (⟨i.val + 1, by omega⟩ : Fin l) < ⟨l - 1, by omega⟩ := by
            by_contra hle
            have hge : l - 1 ≤ i.val + 1 := by simpa [Fin.lt_def] using hle
            have heq : (⟨i.val + 1, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ :=
              Fin.ext (by have hi2 := i.isLt; dsimp at *; omega)
            rw [heq] at hA0; exact (hsepX _ hA0 _ hq_last_B).ne rfl
          have ha₁_mem : q ⟨0, by omega⟩ ∈ A := by
            have ha₁AB : q ⟨0, by omega⟩ ∈ A ∨ q ⟨0, by omega⟩ ∈ B := by
              simpa using hqAB (Set.mem_range_self _)
            rcases ha₁AB with ha₁A | ha₁B
            · exact ha₁A
            · exfalso; exact (hsepX _ hA0 _ ha₁B).not_gt (hq.1 h0lt)
          have hbelow := hq.strictBelowLine_right h0lt hlt_last
          have habove := hB_above (q ⟨0, by omega⟩) ha₁_mem (q ⟨i.val + 1, by omega⟩) hA0
            (hq.injective.ne h0lt.ne) (q ⟨l - 1, by omega⟩) hq_last_B
          exact habove.2.not_gt hbelow.2
        · exact hB0
      apply hB_free.2
      let ι : Fin (l - 1) ↪o Fin l :=
        { toFun := fun i ↦ ⟨i.val + 1, by omega⟩
          inj' := fun a b hab ↦ Fin.ext (by
            have hval : a.val + 1 = b.val + 1 := congrArg Fin.val hab; omega)
          map_rel_iff' := fun {a b} ↦ by
            change a.val + 1 ≤ b.val + 1 ↔ a.val ≤ b.val
            omega }
      refine hasCap_iff_exists_isCapSeq.mpr ⟨q ∘ ι, ?_, hq.comp_orderEmbedding ι⟩
      rintro _ ⟨i, rfl⟩; exact hq_rest i

/-- Translational separation lemma: given two finite planar generic sets `A` and `B`, there
exists `v` such that `A` and `B.image (· + v)` satisfy all separation conditions. -/
theorem exists_vadd_separated_of_isPlanarGeneric [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      (∀ a ∈ A, ∀ b ∈ B.image (· + v), a 0 < b 0) ∧
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ 0 ≠ a₂ 0 → ∀ b ∈ B.image (· + v), StrictAboveLine a₁ a₂ b) ∧
      (∀ b₁ ∈ B.image (· + v), ∀ b₂ ∈ B.image (· + v), b₁ 0 ≠ b₂ 0 →
        ∀ a ∈ A, StrictBelowLine b₁ b₂ a) := by
  classical
  let X₁ : ℝ := 1 + ∑ a ∈ A, |a 0| + ∑ b ∈ B, |b 0|
  let B₁ : Finset (EuclideanSpace ℝ (Fin 2)) := B.image (· + planarPoint X₁ 0)
  have hsepX : ∀ a ∈ A, ∀ b ∈ B₁, a 0 < b 0 := by
    intro a ha b hb
    rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
    have ha_le : a 0 ≤ ∑ x ∈ A, |x 0| :=
      (le_abs_self (a 0)).trans (Finset.single_le_sum (fun x _ ↦ abs_nonneg (x 0)) ha)
    have hb_le : -b₀ 0 ≤ ∑ y ∈ B, |y 0| :=
      (neg_le_abs (b₀ 0)).trans (Finset.single_le_sum (fun y _ ↦ abs_nonneg (y 0)) hb₀)
    simp only [PiLp.add_apply, planarPoint_apply_zero]; linarith
  let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun a₁ a₂ b ↦ |a₁ 1 + planarSlope a₁ a₂ * (b 0 - a₁ 0) - b 1|
  let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun b₁ b₂ a ↦ |a 1 - (b₁ 1 + planarSlope b₁ b₂ * (a 0 - b₁ 0))|
  let M₁ : ℝ := ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ b ∈ B₁, f₁ a₁ a₂ b
  let M₂ : ℝ := ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₁, ∑ a ∈ A, f₂ b₁ b₂ a
  let Y₀ : ℝ := 1 + M₁ + M₂
  have hM₁_nonneg : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₂_nonneg : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨planarPoint X₁ Y₀, ?_, ?_, ?_⟩
  · intro a ha b hb
    rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
    simpa [PiLp.add_apply] using hsepX a ha (b₀ + planarPoint X₁ 0) (Finset.mem_image_of_mem _ hb₀)
  · intro a₁ ha₁ a₂ ha₂ hne b hb
    rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
    let b₁ : EuclideanSpace ℝ (Fin 2) := b₀ + planarPoint X₁ 0
    have hb₁_mem : b₁ ∈ B₁ := Finset.mem_image_of_mem _ hb₀
    have hterm : f₁ a₁ a₂ b₁ ≤ M₁ :=
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hb₁_mem).trans
        ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ha₂).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ha₁))
    have hle : a₁ 1 + planarSlope a₁ a₂ * (b₁ 0 - a₁ 0) - b₁ 1 ≤ M₁ :=
      (le_abs_self _).trans hterm
    refine ⟨hne, ?_⟩
    have hx : (b₀ + planarPoint X₁ Y₀) 0 = b₁ 0 := by simp [b₁]
    have hy : (b₀ + planarPoint X₁ Y₀) 1 = b₁ 1 + Y₀ := by simp [b₁]
    rw [hx, hy]; linarith
  · intro x hx y hy hne a ha
    rcases Finset.mem_image.mp hx with ⟨b₀, hb₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b₂, hb₂, rfl⟩
    let u₁ : EuclideanSpace ℝ (Fin 2) := b₀ + planarPoint X₁ 0
    let u₂ : EuclideanSpace ℝ (Fin 2) := b₂ + planarPoint X₁ 0
    have hu₁_mem : u₁ ∈ B₁ := Finset.mem_image_of_mem _ hb₀
    have hu₂_mem : u₂ ∈ B₁ := Finset.mem_image_of_mem _ hb₂
    have hterm : f₂ u₁ u₂ a ≤ M₂ :=
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) ha).trans
        ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hu₂_mem).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hu₁_mem))
    have hle : a 1 - (u₁ 1 + planarSlope u₁ u₂ * (a 0 - u₁ 0)) ≤ M₂ :=
      (le_abs_self _).trans hterm
    refine ⟨hne, ?_⟩
    have hslope : planarSlope (b₀ + planarPoint X₁ Y₀) (b₂ + planarPoint X₁ Y₀) =
        planarSlope u₁ u₂ := by
      simp only [planarSlope_def, PiLp.add_apply, planarPoint_apply_zero, planarPoint_apply_one,
        u₁, u₂]; ring_nf
    have hx' : (b₀ + planarPoint X₁ Y₀) 0 = u₁ 0 := by simp [u₁]
    have hy' : (b₀ + planarPoint X₁ Y₀) 1 = u₁ 1 + Y₀ := by simp [u₁]
    rw [hslope, hx', hy']; linarith

/-- **Erdős–Szekeres Cups-vs-Caps Tightness (1935)**: for all `2 ≤ k` and `2 ≤ l`, there exists
a planar generic finset `P` of cardinality `(k + l - 4).choose (k - 2)` that is
`(k, l)`-cup-cap-free. -/
theorem exists_isCupCapFree_card_eq :
    ∀ (s k l : ℕ), 2 ≤ k → 2 ≤ l → k + l = s →
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l ∧
        P.card = (k + l - 4).choose (k - 2) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l hk hl hkl
    rcases eq_or_lt_of_le hk with rfl | hk3
    · refine ⟨{planarPoint 0 0}, by simp,
        ⟨?_, ?_⟩, by simp⟩
      · rintro ⟨C, hCS, hcard, _⟩
        have hle := Finset.card_le_card (Finset.coe_subset.mp hCS)
        simp only [Finset.card_singleton] at hle; omega
      · rintro ⟨C, hCS, hcard, _⟩
        have hle := Finset.card_le_card (Finset.coe_subset.mp hCS)
        simp only [Finset.card_singleton] at hle; omega
    · rcases eq_or_lt_of_le hl with rfl | hl3
      · have hch : (k + 2 - 4).choose (k - 2) = 1 := by
          have : k + 2 - 4 = k - 2 := by omega
          rw [this, Nat.choose_self]
        refine ⟨{planarPoint 0 0}, by simp,
          ⟨?_, ?_⟩, ?_⟩
        · rintro ⟨C, hCS, hcard, _⟩
          have hle := Finset.card_le_card (Finset.coe_subset.mp hCS)
          simp only [Finset.card_singleton] at hle; omega
        · rintro ⟨C, hCS, hcard, _⟩
          have hle := Finset.card_le_card (Finset.coe_subset.mp hCS)
          simp only [Finset.card_singleton] at hle; omega
        · rw [Finset.card_singleton, hch]
      · classical
        obtain ⟨A, hA_gen, hA_free, hA_card⟩ :=
          ih (k - 1 + l) (by omega) (k - 1) l (by omega) hl rfl
        obtain ⟨B₀, hB₀_gen, hB₀_free, hB₀_card⟩ :=
          ih (k + (l - 1)) (by omega) k (l - 1) hk (by omega) rfl
        obtain ⟨v, hsepX, hB_above, hA_below⟩ := exists_vadd_separated_of_isPlanarGeneric A B₀
        let B : Finset (EuclideanSpace ℝ (Fin 2)) := B₀.image (· + v)
        have hB_gen : IsPlanarGeneric (B : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [Finset.coe_image, isPlanarGeneric_image_add_right]; exact hB₀_gen
        have hB_free : IsCupCapFree (B : Set (EuclideanSpace ℝ (Fin 2))) k (l - 1) := by
          rcases hB₀_free with ⟨h1, h2⟩
          refine ⟨fun ⟨C, hCS, hcard, hcup⟩ ↦ h1 ?_, fun ⟨C, hCS, hcard, hcap⟩ ↦ h2 ?_⟩
          · refine ⟨C.image (· + (-v)), ?_, ?_, (isCup_image_add_right_iff C (-v)).mpr hcup⟩
            · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
              have hyB : y ∈ (B : Set _) := hCS hy
              rw [Finset.coe_image] at hyB; rcases hyB with ⟨z, hz, rfl⟩; simpa using hz
            · rw [Finset.card_image_of_injective _ (add_left_injective (-v)), hcard]
          · refine ⟨C.image (· + (-v)), ?_, ?_, (isCap_image_add_right_iff C (-v)).mpr hcap⟩
            · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
              have hyB : y ∈ (B : Set _) := hCS hy
              rw [Finset.coe_image] at hyB; rcases hyB with ⟨z, hz, rfl⟩; simpa using hz
            · rw [Finset.card_image_of_injective _ (add_left_injective (-v)), hcard]
        obtain ⟨hU_gen, hU_card, hU_free⟩ :=
          isPlanarGeneric_and_isCupCapFree_union_of_separated (by omega) (by omega)
            hA_gen hB_gen hA_free hB_free hsepX
            (fun a₁ ha₁ a₂ ha₂ hne ↦ hB_above a₁ ha₁ a₂ ha₂ (hA_gen.fst_ne ha₁ ha₂ hne))
            (fun b₁ hb₁ b₂ hb₂ hne ↦ hA_below b₁ hb₁ b₂ hb₂ (hB_gen.fst_ne hb₁ hb₂ hne))
        have hB_card : B.card = B₀.card := Finset.card_image_of_injective _ (add_left_injective v)
        have hchoose : (k + l - 4).choose (k - 2) =
            ((k - 1) + l - 4).choose ((k - 1) - 2) + (k + (l - 1) - 4).choose (k - 2) := by
          have ha : k + l - 4 = (k + l - 5) + 1 := by omega
          have hb : k - 2 = (k - 3) + 1 := by omega
          have hc : (k - 1) + l - 4 = k + l - 5 := by omega
          have hd : (k - 1) - 2 = k - 3 := by omega
          have he : k + (l - 1) - 4 = k + l - 5 := by omega
          rw [ha, hb, Nat.choose_succ_succ, hc, hd, he]
        exact ⟨A ∪ B, hU_gen, hU_free, by omega⟩

/-- The **planar cup--cap Ramsey number** $\mathrm{ram}_{\mathrm{c}}(k, \ell)$: the maximum
cardinality of a finite planar generic $(k, \ell)$-cup-cap-free subset of $\mathbb{R}^2$. -/
@[expose] noncomputable def planarCupCapRamsey (k l : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    P.card = n ∧ IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l}

theorem planarCupCapRamsey_def (k l : ℕ) :
    planarCupCapRamsey k l = sSup {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l} := rfl

theorem planarCupCapRamsey_set_nonempty {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l}.Nonempty := by
  refine ⟨0, ∅, Finset.card_empty, by simp, ⟨?_, ?_⟩⟩
  · rintro ⟨C, hCS, hcard, _⟩
    have h0 : C = ∅ := Finset.subset_empty.mp (Finset.coe_subset.mp hCS)
    subst h0; simp at hcard; omega
  · rintro ⟨C, hCS, hcard, _⟩
    have h0 : C = ∅ := Finset.subset_empty.mp (Finset.coe_subset.mp hCS)
    subst h0; simp at hcard; omega

theorem planarCupCapRamsey_set_bddAbove {k l : ℕ} (_hk : 1 ≤ k) (_hl : 1 ≤ l) :
    BddAbove {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l} := by
  let k' := max 2 k; let l' := max 2 l
  refine ⟨(k' + l' - 4).choose (k' - 2), ?_⟩
  rintro n ⟨P, rfl, hP, hfree⟩; by_contra! hgt
  rcases hasCup_or_hasCap_of_card_ge (k' + l') k' l' (le_max_left 2 k) (le_max_left 2 l) rfl
      P hP (Nat.succ_le_of_lt hgt) with hcup | hcap
  · exact hfree.1 (hcup.anti_length (le_max_right 2 k))
  · exact hfree.2 (hcap.anti_length (le_max_right 2 l))

/-- Symmetry $\mathrm{ram}_{\mathrm{c}}(k, \ell) = \mathrm{ram}_{\mathrm{c}}(\ell, k)$. -/
theorem planarCupCapRamsey_symm (k l : ℕ) :
    planarCupCapRamsey k l = planarCupCapRamsey l k := by
  classical
  have heq : {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l} =
      {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) l k} := by
    ext n; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨P, hcard, hgen, hfree⟩ <;> exact ⟨P.image planarReflectY,
      by rw [Finset.card_image_of_injective _ planarReflectY_injective, hcard],
      by rw [Finset.coe_image, isPlanarGeneric_image_planarReflectY]; exact hgen,
      by rw [Finset.coe_image, isCupCapFree_image_planarReflectY_iff]; exact hfree⟩
  simp only [planarCupCapRamsey_def, heq]

@[simp] theorem planarCupCapRamsey_zero_left (l : ℕ) : planarCupCapRamsey 0 l = 0 := by
  have hempty : {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) 0 l} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro P _ _ hfree; exact hfree.1 ⟨∅, by simp, rfl, isCup_empty⟩
  rw [planarCupCapRamsey_def, hempty]; simp

@[simp] theorem planarCupCapRamsey_zero_right (k : ℕ) : planarCupCapRamsey k 0 = 0 := by
  rw [planarCupCapRamsey_symm, planarCupCapRamsey_zero_left]

@[simp] theorem planarCupCapRamsey_one_left (l : ℕ) : planarCupCapRamsey 1 l = 0 := by
  rcases eq_or_ne l 0 with rfl | hl
  · exact planarCupCapRamsey_zero_right 1
  · refine Nat.eq_zero_of_le_zero (csSup_le (planarCupCapRamsey_set_nonempty le_rfl
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hl))) ?_)
    rintro n ⟨P, rfl, _, hfree⟩
    by_contra! hpos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact hfree.1 ⟨{p}, by simpa using hp, rfl, isCup_singleton p⟩

@[simp] theorem planarCupCapRamsey_one_right (k : ℕ) : planarCupCapRamsey k 1 = 0 := by
  rw [planarCupCapRamsey_symm, planarCupCapRamsey_one_left]

/-- **Second Erdős–Szekeres Theorem (1935)**: for all integers `k, l ≥ 2`,
`planarCupCapRamsey k l = (k + l - 4).choose (k - 2)`. -/
theorem planarCupCapRamsey_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    planarCupCapRamsey k l = (k + l - 4).choose (k - 2) := by
  apply le_antisymm
  · refine csSup_le (planarCupCapRamsey_set_nonempty (by omega) (by omega)) ?_
    rintro n ⟨P, rfl, hP, hfree⟩; by_contra! hgt
    rcases hasCup_or_hasCap_of_card_ge (k + l) k l hk hl rfl P hP (Nat.succ_le_of_lt hgt) with
      hc | hc
    · exact hfree.1 hc
    · exact hfree.2 hc
  · obtain ⟨P, hP_gen, hP_free, hP_card⟩ := exists_isCupCapFree_card_eq (k + l) k l hk hl rfl
    rw [← hP_card]
    exact le_csSup (planarCupCapRamsey_set_bddAbove (by omega) (by omega))
      ⟨P, rfl, hP_gen, hP_free⟩

theorem planarCupCapRamsey_two_left {l : ℕ} (hl : 2 ≤ l) : planarCupCapRamsey 2 l = 1 := by
  rw [planarCupCapRamsey_eq le_rfl hl]; simp

theorem planarCupCapRamsey_three_left {l : ℕ} (hl : 2 ≤ l) :
    planarCupCapRamsey 3 l = l - 1 := by
  rw [planarCupCapRamsey_eq (by omega) hl]
  have heq : 3 + l - 4 = l - 1 := by omega
  rw [heq, Nat.choose_one_right]

/-! ### Numerical Evaluations, Non-Vacuity Witnesses, and Genericity Sharpness -/

theorem planarCupCapRamsey_four_four : planarCupCapRamsey 4 4 = 6 := by
  rw [planarCupCapRamsey_eq (by omega) (by omega)]; decide

theorem planarCupCapRamsey_four_five : planarCupCapRamsey 4 5 = 10 := by
  rw [planarCupCapRamsey_eq (by omega) (by omega)]; decide

/-- Canonical 3-cup witness `{(0, 0), (1, 0), (2, 1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cupWitness3 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint 0 0, planarPoint 1 0, planarPoint 2 1}

theorem cupWitness3_def :
    cupWitness3 = {planarPoint 0 0, planarPoint 1 0, planarPoint 2 1} := by
  rfl

/-- Canonical 3-cap witness `{(0, 0), (1, 1), (2, 1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def capWitness3 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint 0 0, planarPoint 1 1, planarPoint 2 1}

theorem capWitness3_def :
    capWitness3 = {planarPoint 0 0, planarPoint 1 1, planarPoint 2 1} := by
  rfl

/-- `cupWitness3` has cardinality `3`, is planar generic, is a cup, and is not a cap. -/
theorem isCup_and_not_isCap_cupWitness3 :
    cupWitness3.card = 3 ∧
      IsPlanarGeneric (cupWitness3 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCup cupWitness3 ∧ ¬ IsCap cupWitness3 := by
  classical
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![planarPoint 0 0, planarPoint 1 0, planarPoint 2 1]
  have hp_seq : IsCupSeq p := ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p],
    fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0
      change planarSlope (p 0) (p 1) < planarSlope (p 1) (p 2)
      simp [p]⟩
  have himg : Finset.univ.image p = cupWitness3 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, cupWitness3,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      rw [← hi]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hcup : IsCup cupWitness3 := himg ▸ hp_seq.isCup_image
  have hcard : cupWitness3.card = 3 := by
    rw [← himg, Finset.card_image_of_injective _ hp_seq.injective, Finset.card_fin]
  exact ⟨hcard, hcup.isPlanarGeneric, hcup,
    fun hcap ↦ not_isCap_of_isCup_of_three_le hcup hcap (by omega)⟩

/-- `capWitness3` has cardinality `3`, is planar generic, is a cap, and is not a cup. -/
theorem isCap_and_not_isCup_capWitness3 :
    capWitness3.card = 3 ∧
      IsPlanarGeneric (capWitness3 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCap capWitness3 ∧ ¬ IsCup capWitness3 := by
  classical
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![planarPoint 0 0, planarPoint 1 1, planarPoint 2 1]
  have hp_seq : IsCapSeq p := ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p],
    fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0
      change planarSlope (p 1) (p 2) < planarSlope (p 0) (p 1)
      simp [p]⟩
  have himg : Finset.univ.image p = capWitness3 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, capWitness3,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      rw [← hi]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hcap : IsCap capWitness3 := himg ▸ hp_seq.isCap_image
  have hcard : capWitness3.card = 3 := by
    rw [← himg, Finset.card_image_of_injective _ hp_seq.injective, Finset.card_fin]
  exact ⟨hcard, hcap.isPlanarGeneric, hcap,
    fun hcup ↦ not_isCap_of_isCup_of_three_le hcup hcap (by omega)⟩

/-- Collinear 3-point sharpness witness `{(0, 0), (1, 1), (2, 2)}` with injective
$x$-coordinates and cardinality `3`, failing `InAffineGeneralPosition` and `(3, 3)`-cup-cap-free.
-/
noncomputable def collinearGenericityWitness3 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint 0 0, planarPoint 1 1, planarPoint 2 2}

theorem collinearGenericityWitness3_def :
    collinearGenericityWitness3 = {planarPoint 0 0, planarPoint 1 1, planarPoint 2 2} := by
  rfl

/-- `collinearGenericityWitness3` proves sharpness of `InAffineGeneralPosition` at `(3, 3)`. -/
theorem collinearGenericityWitness3_spec :
    collinearGenericityWitness3.card = 3 ∧
      Set.InjOn (fun p ↦ p 0) (collinearGenericityWitness3 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ EuclideanSpace.InAffineGeneralPosition
        (collinearGenericityWitness3 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (collinearGenericityWitness3 : Set (EuclideanSpace ℝ (Fin 2))) 3 3 := by
  classical
  have hne01 : planarPoint 0 0 ≠ planarPoint 1 1 := by simp
  have hne02 : planarPoint 0 0 ≠ planarPoint 2 2 := by simp
  have hne12 : planarPoint 1 1 ≠ planarPoint 2 2 := by simp
  have hcard : collinearGenericityWitness3.card = 3 := by
    simp [collinearGenericityWitness3, Finset.card_insert_of_notMem, hne01, hne02, hne12]
  have hxinj : Set.InjOn (fun p ↦ p 0)
      (collinearGenericityWitness3 : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a ha b hb h0
    simp only [collinearGenericityWitness3, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | (simp at h0)
  have hnot_gp : ¬ EuclideanSpace.InAffineGeneralPosition
      (collinearGenericityWitness3 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]; push Not
    refine ⟨planarPoint 0 0, by simp [collinearGenericityWitness3],
      planarPoint 1 1, by simp [collinearGenericityWitness3],
      planarPoint 2 2, by simp [collinearGenericityWitness3], hne01, hne02, hne12, by simp⟩
  have hslope_eq : ∀ p : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Set.range p ⊆ (collinearGenericityWitness3 : Set _) → StrictMono (fun i ↦ p i 0) →
      planarSlope (p 0) (p 1) = planarSlope (p 1) (p 2) := by
    intro p hpS hmono
    have hline : ∀ z ∈ collinearGenericityWitness3, z 1 = z 0 := by
      intro z hz
      simp only [collinearGenericityWitness3, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp
    have hmem : ∀ i : Fin 3, p i ∈ collinearGenericityWitness3 := fun i ↦
      Finset.mem_coe.mp (hpS (Set.mem_range_self i))
    have h01 : (p 0) 0 ≠ (p 1) 0 := (hmono (by decide : (0 : Fin 3) < 1)).ne
    have h12 : (p 1) 0 ≠ (p 2) 0 := (hmono (by decide : (1 : Fin 3) < 2)).ne
    have hm01 : planarSlope (p 0) (p 1) = 1 := by
      rw [planarSlope_def, hline _ (hmem 0), hline _ (hmem 1), div_self (sub_ne_zero.mpr h01.symm)]
    have hm12 : planarSlope (p 1) (p 2) = 1 := by
      rw [planarSlope_def, hline _ (hmem 1), hline _ (hmem 2), div_self (sub_ne_zero.mpr h12.symm)]
    exact hm01.trans hm12.symm
  refine ⟨hcard, hxinj, hnot_gp, ?_, ?_⟩
  · intro hcup; rcases hasCup_iff_exists_isCupSeq.mp hcup with ⟨p, hpS, hp⟩
    exact (hp.2 0 (by decide)).ne (hslope_eq p hpS hp.1)
  · intro hcap; rcases hasCap_iff_exists_isCapSeq.mp hcap with ⟨q, hqS, hq⟩
    exact (hq.2 0 (by decide)).ne (hslope_eq q hqS hq.1).symm

/-- Vertical 2-point sharpness witness `{(0, 0), (0, 1)}` in affine general position with
cardinality `2`, failing $x$-coordinate injectivity and `(2, 2)`-cup-cap-free. -/
noncomputable def verticalGenericityWitness2 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint 0 0, planarPoint 0 1}

theorem verticalGenericityWitness2_def :
    verticalGenericityWitness2 = {planarPoint 0 0, planarPoint 0 1} := by
  rfl

/-- `verticalGenericityWitness2` proves sharpness of $x$-coordinate injectivity at `(2, 2)`. -/
theorem verticalGenericityWitness2_spec :
    verticalGenericityWitness2.card = 2 ∧
      EuclideanSpace.InAffineGeneralPosition
        (verticalGenericityWitness2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Set.InjOn (fun p ↦ p 0) (verticalGenericityWitness2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (verticalGenericityWitness2 : Set (EuclideanSpace ℝ (Fin 2))) 2 2 := by
  classical
  have hne : planarPoint 0 0 ≠ planarPoint 0 1 := by simp
  have hcard : verticalGenericityWitness2.card = 2 := by
    simp [verticalGenericityWitness2, Finset.card_pair hne]
  have hgp : EuclideanSpace.InAffineGeneralPosition
      (verticalGenericityWitness2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
    intro a ha b hb c hc hab hac hbc
    simp only [verticalGenericityWitness2, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
  have hnot_inj : ¬ Set.InjOn (fun p ↦ p 0)
      (verticalGenericityWitness2 : Set (EuclideanSpace ℝ (Fin 2))) := fun hinj ↦
    hne (hinj (by simp [verticalGenericityWitness2]) (by simp [verticalGenericityWitness2])
      (by simp))
  have hno_two : ∀ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
      Set.range p ⊆ (verticalGenericityWitness2 : Set _) → StrictMono (fun i ↦ p i 0) →
      False := by
    intro p hpS hmono
    have h0 : p 0 = planarPoint 0 0 ∨ p 0 = planarPoint 0 1 := by
      simpa [verticalGenericityWitness2] using hpS (Set.mem_range_self 0)
    have h1 : p 1 = planarPoint 0 0 ∨ p 1 = planarPoint 0 1 := by
      simpa [verticalGenericityWitness2] using hpS (Set.mem_range_self 1)
    have hlt := hmono (by decide : (0 : Fin 2) < 1)
    rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1' <;> simp [h0', h1'] at hlt
  refine ⟨hcard, hgp, hnot_inj, ?_, ?_⟩
  · intro hcup; rcases hasCup_iff_exists_isCupSeq.mp hcup with ⟨p, hpS, hp⟩
    exact hno_two p hpS hp.1
  · intro hcap; rcases hasCap_iff_exists_isCapSeq.mp hcap with ⟨q, hqS, hq⟩
    exact hno_two q hqS hq.1

end ErdosSzekeresCupsCaps

end EuclideanGeometry

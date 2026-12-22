module

public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.ThinCoherentConfig

import Mathlib.Data.Fintype.BigOperators

/-!
# Relational Coherent Configurations, WL-Closure, and Orbitals

Combinatorial theory of finite relational coherent configurations and their correspondence with
complex coherent algebras:
1. Directed intersection counts (`relInterCount`), canonical intersection numbers
   (`relIntersectionNumber`), and relational coherent configurations (`IsRelCoherentConfig`),
   showing that every relational coherent configuration is a relational Jordan configuration and
   relating matrix multiplication to `relInterCount`.
2. Equivalence between `IsRelCoherentConfig` and multiplicative closure of `rainbowAlgebra ℂ hS`,
   yielding the canonical bijection `coherentEquiv` with `CoherentAlgebra X`, the relational
   Weisfeiler--Leman closure (`relCoherentClosure`), the fusion inclusion
   `relJordanClosure S ⊑ relCoherentClosure S`, isomorphism invariance
   (`RelRainbowIso.isRelCoherentConfig_iff`), and extraction from indexed matrix coherent
   configurations (`isRelCoherentConfig_range_matrixRel`).
3. $2$-orbit configurations (`orbitalRelSet`), thinness under semiregular group actions, and the
   relational Schurian theorem (`IsRelCoherentConfig.exists_semiregular_orbitalRelSet`).
4. Concrete witnesses (`trivialRelRainbow`, `discreteRelRainbow`, `directedThreeCycleRainbow`).

## Main declarations

* `AssociationScheme.relInterCount`, `AssociationScheme.relIntersectionNumber`,
  `AssociationScheme.IsRelCoherentConfig`,
  `AssociationScheme.IsRelCoherentConfig.isRelJordanConfig`,
  `AssociationScheme.IsRelCoherentConfig.coherentAlgebra`.
* `AssociationScheme.isRelCoherentConfig_iff_mul_mem`,
  `AssociationScheme.CoherentAlgebra.isRelCoherentConfig_relSet`,
  `AssociationScheme.coherentEquiv`, `AssociationScheme.relCoherentClosure`,
  `AssociationScheme.isRelCoherentConfig_relCoherentClosure`,
  `AssociationScheme.isFusion_relJordanClosure_relCoherentClosure`,
  `AssociationScheme.RelRainbowIso.isRelCoherentConfig_iff`,
  `AssociationScheme.isRelCoherentConfig_range_matrixRel`.
* `AssociationScheme.orbitalRelSet`, `AssociationScheme.isRelCoherentConfig_orbitalRelSet`,
  `AssociationScheme.isThinRelRainbow_orbitalRelSet_of_semiregular`,
  `AssociationScheme.IsRelCoherentConfig.exists_semiregular_orbitalRelSet`.
* `AssociationScheme.isRelCoherentConfig_trivialRelRainbow`,
  `AssociationScheme.isRelCoherentConfig_discreteRelRainbow`,
  `AssociationScheme.isRelCoherentConfig_directedThreeCycleRainbow`.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
namespace AssociationScheme

/-! ### Section 1: Relational Coherent Configurations and Coherent Algebras -/

section RelCoherentConfigs
universe u v w
variable {X : Type u} {Y : Type w}

/-- Directed intersection count $|x s \cap y r^{\mathsf{T}}|$ at a pair $(x, y) \in X \times X$.
-/
@[expose] noncomputable def relInterCount (s r : Set (X × X)) (x y : X) : ℕ :=
  (relNbhd s x ∩ relNbhd (relTranspose r) y).ncard

lemma relInterCount_def (s r : Set (X × X)) (x y : X) :
    relInterCount s r x y = (relNbhd s x ∩ relNbhd (relTranspose r) y).ncard := rfl

lemma relInterCount_add_swap (s r : Set (X × X)) (x y : X) :
    relInterCount s r x y + relInterCount r s x y = jordanInterCount s r x y := rfl

lemma relInterCount_eq_card_filter [Fintype X] (s r : Set (X × X)) (x y : X)
    [DecidablePred fun z : X ↦ (x, z) ∈ s ∧ (z, y) ∈ r] :
    relInterCount s r x y = (Finset.univ.filter fun z : X ↦ (x, z) ∈ s ∧ (z, y) ∈ r).card := by
  rw [relInterCount_def, ← Set.ncard_coe_finset]; congr 1; ext z
  simp [mem_relNbhd_iff, mem_relTranspose_iff]

lemma relAdjMatrix_mul_apply_eq_relInterCount [Fintype X] (F : Type v) [Semiring F]
    (s r : Set (X × X)) (x y : X) :
    (relAdjMatrix F s * relAdjMatrix F r) x y = (relInterCount s r x y : F) := by
  classical
  rw [Matrix.mul_apply, relInterCount_eq_card_filter]
  have hterm : ∀ z : X, relAdjMatrix F s x z * relAdjMatrix F r z y =
      if (x, z) ∈ s ∧ (z, y) ∈ r then (1 : F) else 0 := fun z ↦ by
    by_cases hs : (x, z) ∈ s <;> by_cases hr : (z, y) ∈ r <;> simp [hs, hr]
  simp_rw [hterm, Finset.sum_boole]

/-- Canonical intersection number $p_{s, r}^t \in \mathbb{N}$ (defaulting to `0` when
$t = \emptyset$). -/
noncomputable def relIntersectionNumber (s r t : Set (X × X)) : ℕ :=
  @dite _ t.Nonempty (Classical.propDecidable _)
    (fun ht ↦ relInterCount s r ht.some.1 ht.some.2) (fun _ ↦ 0)

lemma relIntersectionNumber_def (s r t : Set (X × X)) :
    relIntersectionNumber s r t = @dite _ t.Nonempty (Classical.propDecidable _)
      (fun ht ↦ relInterCount s r ht.some.1 ht.some.2) (fun _ ↦ 0) := by rfl

/-- A rainbow $S$ on a type $X$ is a *relational coherent configuration* if for every
$s, r, t \in S$, `relInterCount s r x y` is constant on $(x, y) \in t$. -/
@[expose] def IsRelCoherentConfig (S : Set (Set (X × X))) : Prop :=
  IsRelRainbow S ∧ ∀ s ∈ S, ∀ r ∈ S, ∀ t ∈ S, ∃ p : ℕ, ∀ x y : X, (x, y) ∈ t →
    relInterCount s r x y = p

lemma isRelCoherentConfig_def (S : Set (Set (X × X))) :
    IsRelCoherentConfig S = (IsRelRainbow S ∧ ∀ s ∈ S, ∀ r ∈ S, ∀ t ∈ S,
      ∃ p : ℕ, ∀ x y : X, (x, y) ∈ t → relInterCount s r x y = p) := rfl

@[simp, grind =] lemma isRelCoherentConfig_iff {S : Set (Set (X × X))} :
    IsRelCoherentConfig S ↔ IsRelRainbow S ∧ ∀ s ∈ S, ∀ r ∈ S, ∀ t ∈ S,
      ∃ p : ℕ, ∀ x y : X, (x, y) ∈ t → relInterCount s r x y = p := Iff.rfl

namespace IsRelCoherentConfig

section BasicProps
variable {S : Set (Set (X × X))}

lemma isRelRainbow (hC : IsRelCoherentConfig S) : IsRelRainbow S := hC.1

lemma relInterCount_eq (hC : IsRelCoherentConfig S) {s r t : Set (X × X)} (hs : s ∈ S)
    (hr : r ∈ S) (ht : t ∈ S) {x y : X} (hxy : (x, y) ∈ t) :
    relInterCount s r x y = relIntersectionNumber s r t := by
  obtain ⟨p, hp⟩ := hC.2 s hs r hr t ht
  rw [relIntersectionNumber_def]
  split_ifs with hne
  · exact (hp x y hxy).trans (hp _ _ hne.some_mem).symm
  · exact absurd ⟨(x, y), hxy⟩ hne

/-- Every relational coherent configuration is a relational Jordan configuration. -/
theorem isRelJordanConfig (hC : IsRelCoherentConfig S) : IsRelJordanConfig S :=
  ⟨hC.1, fun a ha b hb c hc ↦
    let ⟨p₁, hp₁⟩ := hC.2 a ha b hb c hc
    let ⟨p₂, hp₂⟩ := hC.2 b hb a ha c hc
    ⟨p₁ + p₂, fun u v huv ↦ by rw [← relInterCount_add_swap, hp₁ u v huv, hp₂ u v huv]⟩⟩

lemma relIntersectionNumber_add_swap (hC : IsRelCoherentConfig S) {s r t : Set (X × X)}
    (hs : s ∈ S) (hr : r ∈ S) (ht : t ∈ S) :
    relIntersectionNumber s r t + relIntersectionNumber r s t = jordanIntersectionNumber s r t := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hC.isRelRainbow.nonempty ht
  rw [← hC.relInterCount_eq hs hr ht hxy, ← hC.relInterCount_eq hr hs ht hxy,
    ← hC.isRelJordanConfig.jordanInterCount_eq hs hr ht hxy, relInterCount_add_swap]

end BasicProps

section FintypeBase
variable [Fintype X] {S : Set (Set (X × X))}

lemma mul_relAdjMatrix (F : Type v) [Semiring F] (hC : IsRelCoherentConfig S)
    {s r : Set (X × X)} (hs : s ∈ S) (hr : r ∈ S) :
    let _ : Fintype S := hC.isRelRainbow.finite.fintype
    relAdjMatrix F s * relAdjMatrix F r =
      ∑ t : S, (relIntersectionNumber s r t.val : F) • relAdjMatrix F t.val := by
  classical
  let _ : Fintype S := hC.isRelRainbow.finite.fintype
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    relAdjMatrix_mul_apply_eq_relInterCount]
  let t₀ : S := ⟨relAt S x y, hC.isRelRainbow.relAt_mem x y⟩
  rw [Finset.sum_eq_single t₀]
  · rw [relAdjMatrix_apply_of_mem (hC.isRelRainbow.mem_relAt x y), mul_one,
      hC.relInterCount_eq hs hr t₀.property (hC.isRelRainbow.mem_relAt x y)]
  · intro t _ hne
    rw [relAdjMatrix_apply_of_notMem fun hm ↦
      hne (Subtype.ext (hC.isRelRainbow.relAt_unique t.property hm)), mul_zero]
  · simp

/-- Coherent algebra over $\mathbb{C}$ associated to a relational coherent configuration. -/
noncomputable def coherentAlgebra [DecidableEq X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) : CoherentAlgebra X where
  toSubalgebra :=
    { carrier := (rainbowAlgebra ℂ hC.isRelRainbow).toSubmodule
      one_mem' := (rainbowAlgebra ℂ hC.isRelRainbow).one_mem
      mul_mem' := fun {M N} hM hN ↦ by
        classical
        let _ : Fintype S := hC.isRelRainbow.finite.fintype
        rw [rainbowAlgebra_def] at hM hN ⊢
        refine Submodule.span_induction (p := fun M _ ↦ M * N ∈ _) ?_
          (by rw [Matrix.zero_mul]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mul]; exact Submodule.add_mem _ h₁ h₂)
          (fun c _ _ h₀ ↦ by rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h₀) hM
        rintro _ ⟨s, hs, rfl⟩
        refine Submodule.span_induction (p := fun N _ ↦ relAdjMatrix ℂ s * N ∈ _) ?_
          (by rw [Matrix.mul_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.mul_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun c _ _ h₀ ↦ by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h₀) hN
        rintro _ ⟨r, hr, rfl⟩
        rw [hC.mul_relAdjMatrix ℂ hs hr]
        exact Submodule.sum_mem _ fun t _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨t.val, t.property, rfl⟩)
      add_mem' := fun hM hN ↦ (rainbowAlgebra ℂ hC.isRelRainbow).add_mem hM hN
      zero_mem' := (rainbowAlgebra ℂ hC.isRelRainbow).zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (rainbowAlgebra ℂ hC.isRelRainbow).smul_mem r
          (rainbowAlgebra ℂ hC.isRelRainbow).one_mem }
  allOnes_mem' := (rainbowAlgebra ℂ hC.isRelRainbow).allOnes_mem
  transpose_mem' := fun _ hM ↦ (rainbowAlgebra ℂ hC.isRelRainbow).transpose_mem hM
  hadamard_mem' := fun _ hM _ hN ↦ (rainbowAlgebra ℂ hC.isRelRainbow).hadamard_mem hM hN

@[simp] lemma mem_coherentAlgebra_iff [DecidableEq X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) {M : Matrix X X ℂ} :
    M ∈ hC.coherentAlgebra ↔ M ∈ rainbowAlgebra ℂ hC.isRelRainbow := by rfl

@[simp] lemma coherentAlgebra_toCoherentJordanAlgebra [DecidableEq X]
    {S : Set (Set (X × X))} (hC : IsRelCoherentConfig S) :
    hC.coherentAlgebra.toCoherentJordanAlgebra = coherentJordanAlgebra ℂ hC.isRelJordanConfig :=
  CoherentJordanAlgebra.ext (SetLike.ext fun M ↦ by
    change M ∈ hC.coherentAlgebra.toCoherentJordanAlgebra ↔
      M ∈ coherentJordanAlgebra ℂ hC.isRelJordanConfig
    rw [CoherentAlgebra.mem_toCoherentJordanAlgebra_iff, mem_coherentAlgebra_iff,
      ← CoherentJordanAlgebra.mem_toRainbowAlgebra, toRainbowAlgebra_coherentJordanAlgebra])

end FintypeBase

end IsRelCoherentConfig

/-- A rainbow $S$ on a finite set $X$ is a relational coherent configuration iff $\mathbb{C}[S]$
is closed under matrix multiplication. -/
theorem isRelCoherentConfig_iff_mul_mem [Fintype X] [DecidableEq X] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) :
    IsRelCoherentConfig S ↔
      ∀ s ∈ S, ∀ r ∈ S, relAdjMatrix ℂ s * relAdjMatrix ℂ r ∈ rainbowAlgebra ℂ hS := by
  refine ⟨fun hC s hs r hr ↦ ?_, fun hmul ↦ ⟨hS, fun s hs r hr t ht ↦ ?_⟩⟩
  · rw [← IsRelCoherentConfig.mem_coherentAlgebra_iff hC]
    exact hC.coherentAlgebra.mul_mem (relAdjMatrix_mem_rainbowAlgebra ℂ hS hs)
      (relAdjMatrix_mem_rainbowAlgebra ℂ hS hr)
  · obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hS.nonempty ht
    refine ⟨relInterCount s r x₀ y₀, fun x y hxy ↦ ?_⟩
    have heq := pairSetoid_span_relAdj ℂ hS (p := (x, y)) (q := (x₀, y₀))
      ((hS.relAt_unique ht hxy).symm.trans (hS.relAt_unique ht hp₀)) _
      ((mem_rainbowAlgebra_iff ℂ hS).mp (hmul s hs r hr))
    rw [relAdjMatrix_mul_apply_eq_relInterCount, relAdjMatrix_mul_apply_eq_relInterCount] at heq
    exact Nat.cast_injective heq

/-- The canonical rainbow `W.toCoherentJordanAlgebra.relSet` of any complex `CoherentAlgebra X`
is a relational coherent configuration. -/
theorem CoherentAlgebra.isRelCoherentConfig_relSet [Fintype X] [DecidableEq X]
    (W : CoherentAlgebra X) : IsRelCoherentConfig W.toCoherentJordanAlgebra.relSet := by
  refine (isRelCoherentConfig_iff_mul_mem W.toCoherentJordanAlgebra.isRelRainbow_relSet).mpr
    fun s hs r hr ↦ ?_
  rw [rainbowAlgebra_relSet, CoherentJordanAlgebra.mem_toRainbowAlgebra,
    CoherentAlgebra.mem_toCoherentJordanAlgebra_iff]
  exact W.mul_mem
    ((CoherentAlgebra.mem_toCoherentJordanAlgebra_iff W).mp
      (CoherentJordanAlgebra.mem_toRainbowAlgebra.mp
        (W.toCoherentJordanAlgebra.relAdjMatrix_mem_of_mem_relSet hs)))
    ((CoherentAlgebra.mem_toCoherentJordanAlgebra_iff W).mp
      (CoherentJordanAlgebra.mem_toRainbowAlgebra.mp
        (W.toCoherentJordanAlgebra.relAdjMatrix_mem_of_mem_relSet hr)))

/-- Canonical bijection between complex coherent algebras and relational coherent configurations on
$X$. -/
noncomputable def coherentEquiv (X : Type u) [Fintype X] [DecidableEq X] :
    CoherentAlgebra X ≃ {S : Set (Set (X × X)) // IsRelCoherentConfig S} where
  toFun W := ⟨W.toCoherentJordanAlgebra.relSet, W.isRelCoherentConfig_relSet⟩
  invFun S := S.property.coherentAlgebra
  left_inv W := CoherentAlgebra.ext (SetLike.ext fun M ↦ by
    change M ∈ W.isRelCoherentConfig_relSet.coherentAlgebra ↔ M ∈ W
    rw [IsRelCoherentConfig.mem_coherentAlgebra_iff, rainbowAlgebra_relSet,
      CoherentJordanAlgebra.mem_toRainbowAlgebra, CoherentAlgebra.mem_toCoherentJordanAlgebra_iff])
  right_inv S := Subtype.ext (by
    change S.property.coherentAlgebra.toCoherentJordanAlgebra.relSet = S.val
    simp)

/-- Relational coherent closure (Weisfeiler--Leman closure) $\mathrm{WL}(S)$ of a family of
binary relations $S$. -/
noncomputable def relCoherentClosure [Finite X] (S : Set (Set (X × X))) : Set (Set (X × X)) :=
  let _ := Classical.decEq X; let _ := Fintype.ofFinite X
  (coherentClosure (relAdjMatrix ℂ '' S)).toCoherentJordanAlgebra.relSet

lemma relCoherentClosure_eq_relSet [Fintype X] [DecidableEq X] (S : Set (Set (X × X))) :
    relCoherentClosure S =
      (coherentClosure (relAdjMatrix ℂ '' S)).toCoherentJordanAlgebra.relSet := by
  unfold relCoherentClosure; convert rfl

/-- `relCoherentClosure S` is a relational coherent configuration. -/
theorem isRelCoherentConfig_relCoherentClosure [Finite X] (S : Set (Set (X × X))) :
    IsRelCoherentConfig (relCoherentClosure S) := by
  let _ := Classical.decEq X; let _ := Fintype.ofFinite X
  exact (coherentClosure (relAdjMatrix ℂ '' S)).isRelCoherentConfig_relSet

/-- The relational coherent J-closure $J(S)$ is a fusion of the WL-closure $\mathrm{WL}(S)$:
$J(S) \sqsubseteq \mathrm{WL}(S)$. -/
theorem isFusion_relJordanClosure_relCoherentClosure [Finite X] (S : Set (Set (X × X))) :
    IsFusion (relJordanClosure S) (relCoherentClosure S) := by
  cases nonempty_fintype X; classical
  rw [← rainbowAlgebra_le_iff_isFusion ℂ
    (isRelJordanConfig_relJordanClosure S).isRelRainbow
    (isRelCoherentConfig_relCoherentClosure S).isRelRainbow]
  intro M hM
  rw [RainbowAlgebra.mem_toSubmodule, mem_rainbowAlgebra_iff, relJordanClosure_eq_relSet,
    RainbowAlgebra.span_relAdjMatrix_relSet, CoherentJordanAlgebra.mem_toSubmodule] at hM
  rw [RainbowAlgebra.mem_toSubmodule, mem_rainbowAlgebra_iff, relCoherentClosure_eq_relSet,
    RainbowAlgebra.span_relAdjMatrix_relSet, CoherentJordanAlgebra.mem_toSubmodule]
  exact jordanClosure_le_coherentClosure (relAdjMatrix ℂ '' S) hM

private lemma isRelCoherentConfig_mp [Finite X] [Finite Y] {S : Set (Set (X × X))}
    {S' : Set (Set (Y × Y))} (ψ : RelRainbowIso S S') (hC : IsRelCoherentConfig S) :
    IsRelCoherentConfig S' := by
  cases nonempty_fintype X; cases nonempty_fintype Y; classical
  have hcomm : ∀ (s r : Set (X × X)) (x y : X),
      relInterCount (Prod.map ψ.toEquiv ψ.toEquiv '' s)
        (Prod.map ψ.toEquiv ψ.toEquiv '' r) (ψ.toEquiv x) (ψ.toEquiv y) =
      relInterCount s r x y := fun s r x y ↦ by
    rw [relInterCount_eq_card_filter, relInterCount_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ ψ.toEquiv.symm w) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ ψ.toEquiv.symm.injective h) (fun z hz ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_image, Prod.exists,
        Prod.map_apply, Prod.mk.injEq, true_and] at hw ⊢
      obtain ⟨⟨u₁, u₂, hua, hu₁, hu₂⟩, ⟨v₁, v₂, hvb, hv₁, hv₂⟩⟩ := hw
      rw [ψ.toEquiv.injective hu₁, ψ.toEquiv.eq_symm_apply.mpr hu₂] at hua
      rw [ψ.toEquiv.eq_symm_apply.mpr hv₁, ψ.toEquiv.injective hv₂] at hvb
      exact ⟨hua, hvb⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨ψ.toEquiv z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(x, z), hz.1, rfl⟩, ⟨(z, y), hz.2, rfl⟩⟩, ψ.toEquiv.symm_apply_apply z⟩
  refine ⟨ψ.isRelRainbow_iff.mp hC.1, fun s' hs' r' hr' t' ht' ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := ψ.image_eq' ▸ hs'
  obtain ⟨r, hr, rfl⟩ := ψ.image_eq' ▸ hr'
  obtain ⟨t, ht, rfl⟩ := ψ.image_eq' ▸ ht'
  obtain ⟨p, hp⟩ := hC.2 s hs r hr t ht
  refine ⟨p, fun y₁ y₂ hy ↦ ?_⟩
  obtain ⟨⟨x₁, x₂⟩, hx, hm⟩ := hy; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
  rw [hcomm s r x₁ x₂, hp x₁ x₂ hx]

/-- Combinatorial rainbow isomorphisms preserve `IsRelCoherentConfig`. -/
theorem RelRainbowIso.isRelCoherentConfig_iff [Finite X] [Finite Y] {S : Set (Set (X × X))}
    {S' : Set (Set (Y × Y))} (φ : RelRainbowIso S S') :
    IsRelCoherentConfig S ↔ IsRelCoherentConfig S' :=
  ⟨isRelCoherentConfig_mp φ, isRelCoherentConfig_mp φ.symm⟩

/-- Relational coherent configuration extracted from an indexed matrix coherent configuration. -/
theorem isRelCoherentConfig_range_matrixRel [Fintype X] [DecidableEq X] {I : Type*} [Fintype I]
    {A : I → Matrix X X ℂ} (hC : IsCoherentConfig A) :
    IsRelCoherentConfig (Set.range fun i ↦ matrixRel (A i)) := by
  let W := CoherentAlgebra.ofIsCoherentConfig hC
  have hrel : W.toCoherentJordanAlgebra.relSet = Set.range fun i ↦ matrixRel (A i) := by
    let R := Set.range fun i ↦ matrixRel (A i)
    have hR : IsRelRainbow R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero (hC.isZeroOneMatrix i) (hC.ne_zero i)
        exact ⟨(x, y), hxy⟩
      · intro x y; obtain ⟨i, hi, hu⟩ := hC.existsUnique_apply_eq_one x y
        refine ⟨matrixRel (A i), ⟨⟨i, rfl⟩, hi⟩, ?_⟩
        rintro _ ⟨⟨j, rfl⟩, hj⟩; exact congrArg (fun k ↦ matrixRel (A k)) (hu j hj)
      · obtain ⟨s, hs⟩ := hC.exists_sum_eq_one
        refine ⟨(fun i ↦ matrixRel (A i)) '' s, fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, ?_⟩
        ext ⟨x, y⟩; rw [Set.mem_sUnion, mem_fullDiagRel_iff]; constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, hxy⟩
          exact eq_of_mem_configDiagFinset_of_apply_eq_one hC
            (eq_configDiagFinset_of_sum_eq_one hC hs ▸ hi) hxy
        · rintro rfl; obtain ⟨i, hi, _⟩ := hC.existsUnique_apply_eq_one x x
          have hev := congr_fun (congr_fun hs x) x
          rw [Matrix.sum_apply, Matrix.one_apply_eq] at hev
          have his : i ∈ s := by
            by_contra hnot
            have h0 : ∑ j ∈ s, A j x x = 0 := Finset.sum_eq_zero fun j hj ↦
              apply_eq_zero_of_ne_of_sum_allOnes hC.isZeroOneMatrix hC.sum_eq_allOnes hi
                fun heq ↦ hnot (heq ▸ hj)
            exact zero_ne_one (h0.symm.trans hev)
          exact ⟨matrixRel (A i), ⟨i, his, rfl⟩, hi⟩
      · rintro _ ⟨i, rfl⟩; obtain ⟨i', hi'⟩ := hC.exists_transpose i
        exact ⟨i', by ext ⟨x, y⟩; simp [← hi', Matrix.transpose_apply]⟩
    have hset : Set.range A = relAdjMatrix ℂ '' R := by
      ext M; simp only [Set.mem_range, Set.mem_image, R]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨matrixRel (A i), ⟨i, rfl⟩,
          hi ▸ (hC.isZeroOneMatrix i).relAdjMatrix_matrixRel⟩,
        fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi ▸ (hC.isZeroOneMatrix i).relAdjMatrix_matrixRel.symm⟩⟩
    have halg : W.toCoherentJordanAlgebra.toRainbowAlgebra = rainbowAlgebra ℂ hR :=
      RainbowAlgebra.ext (SetLike.ext fun M ↦ by
        rw [rainbowAlgebra_def]
        change M ∈ W.toCoherentJordanAlgebra.toRainbowAlgebra.toSubmodule ↔
          M ∈ Submodule.span ℂ (relAdjMatrix ℂ '' R)
        rw [RainbowAlgebra.mem_toSubmodule, CoherentJordanAlgebra.mem_toRainbowAlgebra,
          CoherentAlgebra.mem_toCoherentJordanAlgebra_iff,
          CoherentAlgebra.mem_ofIsCoherentConfig_iff hC, hset])
    change (W.toCoherentJordanAlgebra.toRainbowAlgebra).relSet = R
    rw [halg, relSet_rainbowAlgebra]
  exact hrel ▸ W.isRelCoherentConfig_relSet

end RelCoherentConfigs

/-! ### Section 2: Orbital Configurations and the Relational Schurian Theorem -/

section OrbitalConfigs
universe u
variable {X : Type u}

/-- Set of $2$-orbits (orbitals) of a group $H$ acting on $X$. -/
@[expose] def orbitalRelSet (H X : Type*) [Group H] [MulAction H X] : Set (Set (X × X)) :=
  Set.range fun ω : Orbital H X ↦ MulAction.orbitRel.Quotient.orbit ω

lemma orbitalRelSet_def (H X : Type*) [Group H] [MulAction H X] :
    orbitalRelSet H X = Set.range fun ω : Orbital H X ↦ MulAction.orbitRel.Quotient.orbit ω := rfl

/-- The $2$-orbit configuration `orbitalRelSet H X` of any finite group action is a relational
coherent configuration. -/
theorem isRelCoherentConfig_orbitalRelSet (H X : Type*) [Group H] [Finite X] [MulAction H X] :
    IsRelCoherentConfig (orbitalRelSet H X) := by
  cases nonempty_fintype X; classical
  let _ : Fintype (Orbital H X) := Fintype.ofFinite _
  have hrel : (Set.range fun ω : Orbital H X ↦ matrixRel (orbitalAdjMatrix H X ω)) =
      orbitalRelSet H X := by
    ext s; simp only [Set.mem_range, orbitalRelSet_def, orbitalAdjMatrix_def,
      matrixRel_relAdjMatrix]
  exact hrel ▸ isRelCoherentConfig_range_matrixRel (isCoherentConfig_orbital H X)

/-- If $H$ acts semiregularly on $X$, every relation in `orbitalRelSet H X` is thin. -/
theorem isThinRelRainbow_orbitalRelSet_of_semiregular (H X : Type*) [Group H] [Finite X]
    [MulAction H X] (hsemi : ∀ (h : H) (x : X), h • x = x → h = 1) :
    IsThinRelRainbow (orbitalRelSet H X) := by
  cases nonempty_fintype X; classical
  let _ : Fintype (Orbital H X) := Fintype.ofFinite _
  have hT := isThinCoherentConfig_orbital H X hsemi
  rintro _ ⟨ω, rfl⟩ x
  have hm := hT.2 ω
  refine ⟨fun y₁ hy₁ y₂ hy₂ ↦ hm.row_subsingleton x ?_ ?_,
    fun y₁ hy₁ y₂ hy₂ ↦ hm.col_subsingleton x ?_ ?_⟩
  · change orbitalAdjMatrix H X ω x y₁ = 1
    rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hy₁
  · change orbitalAdjMatrix H X ω x y₂ = 1
    rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hy₂
  · change orbitalAdjMatrix H X ω y₁ x = 1
    rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hy₁
  · change orbitalAdjMatrix H X ω y₂ x = 1
    rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hy₂

/-- **Relational Schurian Theorem**: every thin relational coherent configuration on a finite type
equals the $2$-orbit configuration of a semiregular subgroup of $\mathrm{Sym}(X)$. -/
theorem IsRelCoherentConfig.exists_semiregular_orbitalRelSet [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (hthin : IsThinRelRainbow S) :
    ∃ H : Subgroup (Equiv.Perm X), (∀ (h : H) (x : X), h • x = x → h = 1) ∧
      S = orbitalRelSet H X := by
  cases nonempty_fintype X; classical
  let W := hC.coherentAlgebra
  let _ : Fintype (Quotient W.pairSetoid) := Fintype.ofFinite _
  have hp_iff : ∀ p q : X × X,
      W.toCoherentJordanAlgebra.toRainbowAlgebra.pairSetoid.r p q ↔ W.pairSetoid.r p q :=
    fun p q ↦ by
      rw [RainbowAlgebra.pairSetoid_def, CoherentAlgebra.pairSetoid_def]
      constructor
      · intro h M hM
        exact h M (CoherentJordanAlgebra.mem_toRainbowAlgebra.mpr
          ((CoherentAlgebra.mem_toCoherentJordanAlgebra_iff W).mpr hM))
      · intro h M hM
        exact h M ((CoherentAlgebra.mem_toCoherentJordanAlgebra_iff W).mp
          (CoherentJordanAlgebra.mem_toRainbowAlgebra.mp hM))
  have hCW : IsCoherentConfig W.basisAdj := W.isCoherentConfig_basisAdj
  have hTW : IsThinCoherentConfig W.basisAdj := ⟨hCW, fun c ↦ by
    have hs_in : {p : X × X | Quotient.mk W.pairSetoid p = c} ∈ S := by
      have hc_eq : {p : X × X | Quotient.mk W.pairSetoid p = c} =
          {q : X × X | W.toCoherentJordanAlgebra.toRainbowAlgebra.pairSetoid.r c.out q} := by
        ext q
        exact ⟨fun hq ↦ (hp_iff c.out q).mpr (Quotient.exact ((Quotient.out_eq c).trans hq.symm)),
          fun hq ↦ (Quotient.sound ((hp_iff c.out q).mp hq)).symm.trans (Quotient.out_eq c)⟩
      have hmem : {p : X × X | Quotient.mk W.pairSetoid p = c} ∈
          W.toCoherentJordanAlgebra.relSet := ⟨c.out, hc_eq.symm⟩
      have hS : W.toCoherentJordanAlgebra.relSet = S := by simp [W]
      exact hS ▸ hmem
    have hts := hthin _ hs_in
    refine ⟨fun x y₁ hy₁ y₂ hy₂ ↦ (hts x).1 ?_ ?_, fun y x₁ hx₁ x₂ hx₂ ↦ (hts y).2 ?_ ?_⟩ <;>
    · rw [W.basisAdj_def] at *; by_contra hnot
      have h0 : relAdjMatrix ℂ {p | Quotient.mk W.pairSetoid p = c} _ _ = 0 :=
        relAdjMatrix_apply_of_notMem hnot
      simp_all⟩
  let H := configAutGroup W.basisAdj
  let _ : Fintype (Orbital H X) := Fintype.ofFinite _
  obtain ⟨hsemi, _, ⟨e, he⟩, _⟩ := hTW.exists_semiregular_orbital
  refine ⟨H, hsemi, ?_⟩
  ext s; simp only [orbitalRelSet_def, Set.mem_range]; constructor
  · intro hs
    have hsc : s ∈ W.toCoherentJordanAlgebra.relSet := by
      have hS : W.toCoherentJordanAlgebra.relSet = S := by simp [W]
      exact hS ▸ hs
    obtain ⟨p₀, rfl⟩ := hsc
    let c : Quotient W.pairSetoid := Quotient.mk W.pairSetoid p₀
    refine ⟨e.symm c, ?_⟩
    have hm : orbitalAdjMatrix H X (e.symm c) = W.basisAdj c := by simpa using he (e.symm c)
    have hrel := congr_arg (matrixRel (R := ℂ)) hm
    rw [orbitalAdjMatrix_def, matrixRel_relAdjMatrix, W.basisAdj_def,
      matrixRel_relAdjMatrix] at hrel
    rw [hrel]; ext q
    exact ⟨fun hq ↦ (hp_iff p₀ q).mpr (Quotient.exact hq.symm),
      fun hq ↦ (Quotient.sound ((hp_iff p₀ q).mp hq)).symm⟩
  · rintro ⟨ω, rfl⟩
    have hm := congr_arg (matrixRel (R := ℂ)) (he ω)
    rw [orbitalAdjMatrix_def, matrixRel_relAdjMatrix, W.basisAdj_def,
      matrixRel_relAdjMatrix] at hm
    rw [hm]
    have hmem : {p | Quotient.mk W.pairSetoid p = e ω} ∈ W.toCoherentJordanAlgebra.relSet :=
      ⟨(e ω).out, by
        ext q
        exact ⟨fun hq ↦ (Quotient.sound ((hp_iff (e ω).out q).mp hq)).symm.trans
            (Quotient.out_eq _),
          fun hq ↦ (hp_iff (e ω).out q).mpr (Quotient.exact ((Quotient.out_eq _).trans hq.symm))⟩⟩
    have hS : W.toCoherentJordanAlgebra.relSet = S := by simp [W]
    exact hS ▸ hmem

end OrbitalConfigs

/-! ### Section 3: Concrete Relational Coherent Witnesses -/

section Witnesses

/-- On any finite type `X`, `trivialRelRainbow X` is a relational coherent configuration. -/
theorem isRelCoherentConfig_trivialRelRainbow (X : Type*) [Finite X] :
    IsRelCoherentConfig (trivialRelRainbow X) := by
  cases nonempty_fintype X; classical
  rcases isEmpty_or_nonempty X with hemp | _
  · exact ⟨isRelRainbow_trivialRelRainbow X, fun _ _ _ _ _ _ ↦ ⟨0, fun x _ _ ↦ hemp.elim x⟩⟩
  · refine (isRelCoherentConfig_iff_mul_mem (isRelRainbow_trivialRelRainbow X)).mpr ?_
    intro s hs r hr
    rw [rainbowAlgebra_trivialRelRainbow]
    have hbot : ∀ u ∈ trivialRelRainbow X, relAdjMatrix ℂ u ∈ (⊥ : RainbowAlgebra X ℂ) :=
      fun u hu ↦ by
        rw [← rainbowAlgebra_trivialRelRainbow]
        exact relAdjMatrix_mem_rainbowAlgebra ℂ (isRelRainbow_trivialRelRainbow X) hu
    have hM := hbot s hs; have hN := hbot r hr
    change relAdjMatrix ℂ s ∈ (⊥ : RainbowAlgebra X ℂ).toSubmodule at hM
    change relAdjMatrix ℂ r ∈ (⊥ : RainbowAlgebra X ℂ).toSubmodule at hN
    change relAdjMatrix ℂ s * relAdjMatrix ℂ r ∈ (⊥ : RainbowAlgebra X ℂ).toSubmodule
    rw [bot_eq_span_one_allOnes] at hM hN ⊢
    refine Submodule.span_induction (p := fun M _ ↦ M * relAdjMatrix ℂ r ∈ _) ?_
      (by rw [Matrix.zero_mul]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mul]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ h₀ ↦ by rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h₀) hM
    rintro _ (rfl | rfl)
    · rw [one_mul]; exact hN
    · refine Submodule.span_induction (p := fun N _ ↦ allOnes X ℂ * N ∈ _) ?_
        (by rw [Matrix.mul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.mul_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ h₀ ↦ by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h₀) hN
      rintro _ (rfl | rfl)
      · rw [mul_one]; exact Submodule.subset_span (by simp)
      · rw [show allOnes X ℂ * allOnes X ℂ = (Fintype.card X : ℂ) • allOnes X ℂ from by
          ext x y; simp [Matrix.mul_apply, Finset.sum_const]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- On any finite type `X`, `discreteRelRainbow X` is a relational coherent configuration. -/
theorem isRelCoherentConfig_discreteRelRainbow (X : Type*) [Finite X] :
    IsRelCoherentConfig (discreteRelRainbow X) := by
  cases nonempty_fintype X; classical
  refine (isRelCoherentConfig_iff_mul_mem (isRelRainbow_discreteRelRainbow X)).mpr fun s _ r _ ↦ ?_
  rw [rainbowAlgebra_discreteRelRainbow]; exact RainbowAlgebra.mem_top _

/-- The directed $3$-cycle rainbow `directedThreeCycleRainbow` on `ZMod 3` is a relational coherent
configuration. -/
theorem isRelCoherentConfig_directedThreeCycleRainbow :
    IsRelCoherentConfig directedThreeCycleRainbow := by
  refine ⟨isRelRainbow_directedThreeCycleRainbow, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  have hp : ∃ p : ℕ, ∀ x y : ZMod 3, directedThreeCycleClass x y = k →
      (Finset.univ.filter fun z : ZMod 3 ↦
        directedThreeCycleClass x z = i ∧ directedThreeCycleClass z y = j).card = p := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  obtain ⟨p, hp⟩ := hp
  refine ⟨p, fun x y hxy ↦ ?_⟩
  change directedThreeCycleClass x y = k at hxy
  rw [← hp x y hxy]
  classical
  rw [relInterCount_eq_card_filter]
  refine Finset.card_bij (fun z _ ↦ z)
    (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
    (fun _ _ _ _ h ↦ h)
    (fun z hz ↦ ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)

end Witnesses
end AssociationScheme

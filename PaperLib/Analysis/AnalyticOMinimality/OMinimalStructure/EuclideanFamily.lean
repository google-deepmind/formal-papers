module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.EuclideanDefinable

import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic

/-!
# Euclidean and Real-Parameterized Definable Families

Develops definable Euclidean-parameterized and `ℝ`-parameterized families of sets and maps over
`Real.OMinimalStructure` on canonical Euclidean space `EuclideanSpace ℝ (Fin n)`, including fiber
and parameter/domain extraction, constant families, uncurrying to total-space maps, composition,
inverse-family definability under fiberwise bijections, and concrete positive and negative
witnesses under standard Lean axioms.

## Main declarations

- `Real.OMinimalStructure.IsDefinableEuclideanFamily`: definable families `(Z t)_{t ∈ B}` of
  subsets of `EuclideanSpace ℝ (Fin n)` parameterized by `B ⊆ EuclideanSpace ℝ (Fin k)`, with
  `_def`, `_iff`, `.fiber`, `.const`, `.definable_base`, `.congr`, `.mono`, `.inter`, `.union`,
  and `.sdiff`.
- `Real.OMinimalStructure.IsDefinableEuclideanMapFamily`: definable families of Euclidean maps
  `(φ t : Dom t → ℝ^m)_{t ∈ B}`, with `_def`, `_iff`,
  `isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap`, `.fiber`, `.definable_dom`, `.id`,
  `.congr`, `.mono`, `.of_isDefinableEuclideanMap`, `.comp`, `.comp_of_isDefinableEuclideanMap`,
  `.inv_of_bijOn`, and `.invFunOn_of_bijOn`.
- `Real.OMinimalStructure.IsDefinableRealFamily`: definable `ℝ`-indexed families of sets
  `(Z t)_{t ∈ B}` for `B ⊆ ℝ`, with `_def`, `_iff`, `isDefinableRealFamily_iff_isDefinable`,
  `.totalSpace`, `.fiber`, `.definable_param`, `.const`, `.congr`, `.mono`, `.inter`, `.union`,
  and `.sdiff`.
- `Real.OMinimalStructure.IsDefinableRealMapFamily`: definable `ℝ`-indexed families of Euclidean
  maps, with `_def`, `_iff`, `isDefinableRealMapFamily_iff_isDefinable`,
  `isDefinableRealMapFamily_iff_isDefinableEuclideanMap`, `.fiber`, `.isDefinableEuclideanMap`,
  `.definable_dom`, `.id`, `.congr`, `.mono`, `.of_isDefinableEuclideanMap`, `.comp`,
  `.comp_of_isDefinableEuclideanMap`, `.inv_of_bijOn`, and `.invFunOn_of_bijOn`.
- `Real.OMinimalStructure.isDefinableRealFamily_sphere`,
  `Real.OMinimalStructure.exists_isDefinableRealFamily_sphere`,
  `Real.OMinimalStructure.isDefinableRealMapFamily_smul`,
  `Real.OMinimalStructure.exists_isDefinableRealMapFamily_smul`,
  `Real.OMinimalStructure.not_isDefinableRealFamily_intCast`,
  `Real.OMinimalStructure.not_isDefinableRealFamily_singleton_sin`,
  `Real.OMinimalStructure.not_isDefinableRealMapFamily_sin`: positive and negative witnesses.

## References

* Anna Valette, Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence*,
  arXiv:2403.03164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Real

namespace OMinimalStructure

/-! ### Definable Euclidean Families of Sets -/

/-- A family `(Z t)_{t ∈ B}` of subsets of `EuclideanSpace ℝ (Fin n)` parameterized by
`B ⊆ EuclideanSpace ℝ (Fin k)` is definable in `D` if `⋃_{t ∈ B} {t} × Z t` is `D`-definable in
`Fin (k + n) → ℝ`. -/
def IsDefinableEuclideanFamily (D : OMinimalStructure) {k n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin k)))
    (Z : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  D.IsDefinable {z : Fin (k + n) → ℝ |
    WithLp.toLp 2 (splitLeft z) ∈ B ∧
    WithLp.toLp 2 (splitRight z) ∈ Z (WithLp.toLp 2 (splitLeft z))}

/-- Definitional equation for `Real.OMinimalStructure.IsDefinableEuclideanFamily`. -/
lemma isDefinableEuclideanFamily_def (D : OMinimalStructure) {k n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin k)))
    (Z : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))) :
    D.IsDefinableEuclideanFamily B Z =
      D.IsDefinable {z : Fin (k + n) → ℝ |
        WithLp.toLp 2 (splitLeft z) ∈ B ∧
        WithLp.toLp 2 (splitRight z) ∈ Z (WithLp.toLp 2 (splitLeft z))} := by rfl

/-- Characterization of `Real.OMinimalStructure.IsDefinableEuclideanFamily`. -/
@[simp, grind =] lemma isDefinableEuclideanFamily_iff {D : OMinimalStructure} {k n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin k))}
    {Z : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))} :
    D.IsDefinableEuclideanFamily B Z ↔
      D.IsDefinable {z : Fin (k + n) → ℝ |
        WithLp.toLp 2 (splitLeft z) ∈ B ∧
        WithLp.toLp 2 (splitRight z) ∈ Z (WithLp.toLp 2 (splitLeft z))} := Iff.rfl

namespace IsDefinableEuclideanFamily

variable {D : OMinimalStructure} {k n : ℕ} {B B' : Set (EuclideanSpace ℝ (Fin k))}
  {Z Z₁ Z₂ : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}

/-- Every fiber `Z t` (`t ∈ B`) of a `D`-definable Euclidean family is `D`-definable. -/
theorem fiber (hZ : D.IsDefinableEuclideanFamily B Z)
    (t : EuclideanSpace ℝ (Fin k)) (ht : t ∈ B) : D.IsDefinableEuclidean (Z t) := by
  rw [isDefinableEuclidean_iff]
  rw [isDefinableEuclideanFamily_iff] at hZ
  refine (IsDefinable.fiber_left hZ t.ofLp).of_eq (Set.ext fun _ ↦ ?_)
  simp only [mem_ofPred_eq, splitLeft_append, splitRight_append, ht, true_and]

/-- A constant Euclidean family `t ↦ M` over a `D`-definable parameter set `B` with `M`
`D`-definable is a `D`-definable Euclidean family. -/
theorem const (hB : D.IsDefinableEuclidean B) {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : D.IsDefinableEuclidean M) : D.IsDefinableEuclideanFamily B (fun _ ↦ M) := by
  rw [isDefinableEuclideanFamily_iff]
  rw [isDefinableEuclidean_iff] at hB hM
  exact (hB.prod hM).of_eq (Set.ext fun _ ↦ Iff.rfl)

/-- If every fiber `Z t` (`t ∈ B`) of a `D`-definable Euclidean family is nonempty, then the
parameter set `B` is `D`-definable Euclidean. -/
theorem definable_base (hZ : D.IsDefinableEuclideanFamily B Z)
    (hne : ∀ t ∈ B, (Z t).Nonempty) : D.IsDefinableEuclidean B := by
  rw [isDefinableEuclidean_iff]
  rw [isDefinableEuclideanFamily_iff] at hZ
  refine hZ.exists_append.of_eq (Set.ext fun w ↦ ?_)
  simp only [mem_ofPred_eq, splitLeft_append, splitRight_append]
  refine ⟨fun ⟨_, htB, _⟩ ↦ htB, fun hwB ↦ ?_⟩
  obtain ⟨y, hy⟩ := hne _ hwB
  exact ⟨y.ofLp, hwB, by simpa only [WithLp.toLp_ofLp] using hy⟩

/-- Transport of `IsDefinableEuclideanFamily` under fiberwise equality on `B`. -/
theorem congr (hZ : D.IsDefinableEuclideanFamily B Z₁) (hEq : ∀ t ∈ B, Z₁ t = Z₂ t) :
    D.IsDefinableEuclideanFamily B Z₂ := by
  rw [isDefinableEuclideanFamily_iff] at hZ ⊢
  refine hZ.of_eq (Set.ext fun z ↦ and_congr_right fun htB ↦ ?_)
  rw [hEq _ htB]

/-- Restriction of a `D`-definable Euclidean family to a `D`-definable subset `B' ⊆ B`. -/
theorem mono (hZ : D.IsDefinableEuclideanFamily B Z) (hB' : D.IsDefinableEuclidean B')
    (hsub : B' ⊆ B) : D.IsDefinableEuclideanFamily B' Z := by
  rw [isDefinableEuclideanFamily_iff] at hZ ⊢
  rw [isDefinableEuclidean_iff] at hB'
  refine (hZ.inter hB'.preimage_splitLeft).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, hxZ⟩, htB'⟩ ↦ ⟨htB', hxZ⟩, fun ⟨htB', hxZ⟩ ↦ ⟨⟨hsub htB', hxZ⟩, htB'⟩⟩

/-- Fiberwise intersection of two `D`-definable Euclidean families over `B`. -/
theorem inter (hZ₁ : D.IsDefinableEuclideanFamily B Z₁)
    (hZ₂ : D.IsDefinableEuclideanFamily B Z₂) :
    D.IsDefinableEuclideanFamily B (fun t ↦ Z₁ t ∩ Z₂ t) := by
  rw [isDefinableEuclideanFamily_iff] at hZ₁ hZ₂ ⊢
  refine (hZ₁.inter hZ₂).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

/-- Fiberwise union of two `D`-definable Euclidean families over `B`. -/
theorem union (hZ₁ : D.IsDefinableEuclideanFamily B Z₁)
    (hZ₂ : D.IsDefinableEuclideanFamily B Z₂) :
    D.IsDefinableEuclideanFamily B (fun t ↦ Z₁ t ∪ Z₂ t) := by
  rw [isDefinableEuclideanFamily_iff] at hZ₁ hZ₂ ⊢
  refine (hZ₁.union hZ₂).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- Fiberwise difference of two `D`-definable Euclidean families over `B`. -/
theorem sdiff (hZ₁ : D.IsDefinableEuclideanFamily B Z₁)
    (hZ₂ : D.IsDefinableEuclideanFamily B Z₂) :
    D.IsDefinableEuclideanFamily B (fun t ↦ Z₁ t \ Z₂ t) := by
  rw [isDefinableEuclideanFamily_iff] at hZ₁ hZ₂ ⊢
  refine (hZ₁.sdiff hZ₂).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_sdiff, mem_ofPred_eq]
  tauto

end IsDefinableEuclideanFamily

/-! ### Definable Euclidean Map Families -/

/-- A family of Euclidean maps `(φ t : Dom t → ℝ^m)_{t ∈ B}` parameterized by
`B ⊆ EuclideanSpace ℝ (Fin k)` is definable in `D` if the family of graphs of `φ t` on `Dom t` is
a `D`-definable Euclidean family. -/
def IsDefinableEuclideanMapFamily (D : OMinimalStructure) {k n m : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin k)))
    (Dom : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  D.IsDefinableEuclideanFamily B fun t ↦
    {p : EuclideanSpace ℝ (Fin (n + m)) |
      WithLp.toLp 2 (splitLeft p.ofLp) ∈ Dom t ∧
      WithLp.toLp 2 (splitRight p.ofLp) = φ t (WithLp.toLp 2 (splitLeft p.ofLp))}

/-- Definitional equation for `Real.OMinimalStructure.IsDefinableEuclideanMapFamily`. -/
lemma isDefinableEuclideanMapFamily_def (D : OMinimalStructure) {k n m : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin k)))
    (Dom : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    D.IsDefinableEuclideanMapFamily B Dom φ =
      D.IsDefinableEuclideanFamily B fun t ↦
        {p : EuclideanSpace ℝ (Fin (n + m)) |
          WithLp.toLp 2 (splitLeft p.ofLp) ∈ Dom t ∧
          WithLp.toLp 2 (splitRight p.ofLp) = φ t (WithLp.toLp 2 (splitLeft p.ofLp))} := by rfl

/-- Characterization of `Real.OMinimalStructure.IsDefinableEuclideanMapFamily`. -/
@[simp, grind =] lemma isDefinableEuclideanMapFamily_iff {D : OMinimalStructure} {k n m : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin k))}
    {Dom : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    D.IsDefinableEuclideanMapFamily B Dom φ ↔
      D.IsDefinableEuclideanFamily B fun t ↦
        {p : EuclideanSpace ℝ (Fin (n + m)) |
          WithLp.toLp 2 (splitLeft p.ofLp) ∈ Dom t ∧
          WithLp.toLp 2 (splitRight p.ofLp) = φ t (WithLp.toLp 2 (splitLeft p.ofLp))} := Iff.rfl

/-- Uncurrying equivalence: a family `(φ t : Dom t → ℝ^m)_{t ∈ B}` is a `D`-definable Euclidean
map family if and only if `(t, x) ↦ φ t x` is a `D`-definable Euclidean map on the total space
`{(t, x) | t ∈ B ∧ x ∈ Dom t}` in `EuclideanSpace ℝ (Fin (k + n))`. -/
lemma isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap {D : OMinimalStructure}
    {k n m : ℕ} {B : Set (EuclideanSpace ℝ (Fin k))}
    {Dom : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    D.IsDefinableEuclideanMapFamily B Dom φ ↔
      D.IsDefinableEuclideanMap
        {p : EuclideanSpace ℝ (Fin (k + n)) |
          WithLp.toLp 2 (splitLeft p.ofLp) ∈ B ∧
          WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (WithLp.toLp 2 (splitLeft p.ofLp))}
        (fun p ↦ φ (WithLp.toLp 2 (splitLeft p.ofLp)) (WithLp.toLp 2 (splitRight p.ofLp))) := by
  rw [isDefinableEuclideanMapFamily_iff, isDefinableEuclideanFamily_iff,
    isDefinableEuclideanMap_iff_graph]
  have hassoc : (k + n) + m = k + (n + m) := Nat.add_assoc k n m
  refine ⟨fun h ↦ (h.preimage_coord (Fin.cast hassoc.symm)).of_eq (Set.ext fun w ↦ ?_),
    fun h ↦ (h.preimage_coord (Fin.cast hassoc)).of_eq (Set.ext fun z ↦ ?_)⟩
  · have hL : splitLeft (w ∘ Fin.cast hassoc.symm) = splitLeft (splitLeft w) :=
      funext fun i ↦ congrArg w (Fin.ext rfl)
    have hRL : splitLeft (splitRight (w ∘ Fin.cast hassoc.symm)) = splitRight (splitLeft w) :=
      funext fun j ↦ congrArg w (Fin.ext rfl)
    have hRR : splitRight (splitRight (w ∘ Fin.cast hassoc.symm)) = splitRight w :=
      funext fun l ↦ congrArg w (Fin.ext (by simp [Nat.add_assoc]))
    simp only [mem_ofPred_eq, hL, hRL, hRR]; tauto
  · have hLL : splitLeft (splitLeft (z ∘ Fin.cast hassoc)) = splitLeft z :=
      funext fun i ↦ congrArg z (Fin.ext rfl)
    have hLR : splitRight (splitLeft (z ∘ Fin.cast hassoc)) = splitLeft (splitRight z) :=
      funext fun j ↦ congrArg z (Fin.ext rfl)
    have hR : splitRight (z ∘ Fin.cast hassoc) = splitRight (splitRight z) :=
      funext fun l ↦ congrArg z (Fin.ext (by simp [Nat.add_assoc]))
    simp only [mem_ofPred_eq, hLL, hLR, hR]; tauto

namespace IsDefinableEuclideanMapFamily

variable {D : OMinimalStructure} {k n l m : ℕ}
  {B B' : Set (EuclideanSpace ℝ (Fin k))}
  {Dom Dom' : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
  {φ ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Every fiber map `φ t` (`t ∈ B`) of a `D`-definable Euclidean map family is a `D`-definable
Euclidean map on `Dom t`. -/
theorem fiber (hφ : D.IsDefinableEuclideanMapFamily B Dom φ)
    (t : EuclideanSpace ℝ (Fin k)) (ht : t ∈ B) :
    D.IsDefinableEuclideanMap (Dom t) (φ t) := by
  rw [isDefinableEuclideanMap_iff_graph]
  rw [isDefinableEuclideanMapFamily_iff] at hφ
  have hf := IsDefinableEuclideanFamily.fiber hφ t ht
  rw [isDefinableEuclidean_iff] at hf
  exact hf.of_eq (Set.ext fun _ ↦ Iff.rfl)

/-- The domain family `Dom` of a `D`-definable Euclidean map family over `B` is a `D`-definable
Euclidean family over `B`. -/
theorem definable_dom (hφ : D.IsDefinableEuclideanMapFamily B Dom φ) :
    D.IsDefinableEuclideanFamily B Dom := by
  have hmap := isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap.mp hφ
  rw [isDefinableEuclideanFamily_iff]
  have hdom := hmap.definable_domain
  rw [isDefinableEuclidean_iff] at hdom
  exact hdom.of_eq (Set.ext fun _ ↦ Iff.rfl)

/-- Transport of `IsDefinableEuclideanMapFamily` under fiberwise `Set.EqOn`. -/
theorem congr (hφ : D.IsDefinableEuclideanMapFamily B Dom φ)
    (hEq : ∀ t ∈ B, Set.EqOn (φ t) (ψ t) (Dom t)) :
    D.IsDefinableEuclideanMapFamily B Dom ψ := by
  rw [isDefinableEuclideanMapFamily_iff] at hφ ⊢
  refine IsDefinableEuclideanFamily.congr hφ fun t htB ↦ Set.ext fun p ↦ ?_
  simp only [mem_ofPred_eq]
  exact and_congr_right fun hx ↦ by rw [hEq t htB hx]

/-- Restriction of a `D`-definable Euclidean map family to a `D`-definable Euclidean subfamily
`Dom' t ⊆ Dom t` over `B' ⊆ B`. -/
theorem mono (hφ : D.IsDefinableEuclideanMapFamily B Dom φ)
    (hDom' : D.IsDefinableEuclideanFamily B' Dom')
    (hB' : B' ⊆ B) (hsub : ∀ t ∈ B', Dom' t ⊆ Dom t) :
    D.IsDefinableEuclideanMapFamily B' Dom' φ := by
  have hmap := isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap.mp hφ
  rw [isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap]
  rw [isDefinableEuclideanFamily_iff] at hDom'
  have hDomE : D.IsDefinableEuclidean
      {p : EuclideanSpace ℝ (Fin (k + n)) |
        WithLp.toLp 2 (splitLeft p.ofLp) ∈ B' ∧
        WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom' (WithLp.toLp 2 (splitLeft p.ofLp))} := by
    rw [isDefinableEuclidean_iff]
    exact hDom'.of_eq (Set.ext fun _ ↦ Iff.rfl)
  exact hmap.mono hDomE fun _ ⟨htB', hxDom'⟩ ↦ ⟨hB' htB', hsub _ htB' hxDom'⟩

/-- Restricting a single `D`-definable Euclidean map `r` on `U` to a `D`-definable Euclidean
family `Dom t ⊆ U` (`t ∈ B`) yields a `D`-definable Euclidean map family. -/
theorem of_isDefinableEuclideanMap (hDom : D.IsDefinableEuclideanFamily B Dom)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hr : D.IsDefinableEuclideanMap U r) (hsub : ∀ t ∈ B, Dom t ⊆ U) :
    D.IsDefinableEuclideanMapFamily B Dom (fun _ ↦ r) := by
  rw [isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap]
  rw [isDefinableEuclideanFamily_iff] at hDom
  have hDomE : D.IsDefinableEuclidean
      {p : EuclideanSpace ℝ (Fin (k + n)) |
        WithLp.toLp 2 (splitLeft p.ofLp) ∈ B ∧
        WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (WithLp.toLp 2 (splitLeft p.ofLp))} := by
    rw [isDefinableEuclidean_iff]
    exact hDom.of_eq (Set.ext fun _ ↦ Iff.rfl)
  have hprojR : D.IsDefinableEuclideanMap
      {p : EuclideanSpace ℝ (Fin (k + n)) |
        WithLp.toLp 2 (splitLeft p.ofLp) ∈ B ∧
        WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (WithLp.toLp 2 (splitLeft p.ofLp))}
      (fun p ↦ WithLp.toLp 2 (splitRight p.ofLp)) := by
    rw [isDefinableEuclideanMap_iff]
    rw [isDefinableEuclidean_iff] at hDomE
    exact IsDefinableMap.splitRight hDomE
  exact hr.comp hprojR fun _ ⟨htB, hxDom⟩ ↦ hsub _ htB hxDom

/-- The constant identity map family `t ↦ fun x ↦ x` on a `D`-definable Euclidean family `Dom`
over `B` is a `D`-definable Euclidean map family. -/
theorem id (hDom : D.IsDefinableEuclideanFamily B Dom) :
    D.IsDefinableEuclideanMapFamily B Dom (fun _ x ↦ x) :=
  of_isDefinableEuclideanMap hDom (IsDefinableEuclideanMap.id (IsDefinableEuclidean.univ D n))
    (fun _ _ ↦ Set.subset_univ _)

/-- Fiberwise composition `t ↦ χ t ∘ φ t` of two `D`-definable Euclidean map families over `B`
with `Set.MapsTo (φ t) (Dom t) (Cod t)` is a `D`-definable Euclidean map family. -/
theorem comp {Cod : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin l))}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {χ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hχ : D.IsDefinableEuclideanMapFamily B Cod χ)
    (hφ : D.IsDefinableEuclideanMapFamily B Dom φ)
    (hmaps : ∀ t ∈ B, Set.MapsTo (φ t) (Dom t) (Cod t)) :
    D.IsDefinableEuclideanMapFamily B Dom (fun t ↦ χ t ∘ φ t) := by
  have hφ' := isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap.mp hφ
  have hχ' := isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap.mp hχ
  rw [isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap]
  have hDomE := hφ'.definable_domain
  have hDom_def : D.IsDefinable
      {p : Fin (k + n) → ℝ | WithLp.toLp 2 p ∈
        {p : EuclideanSpace ℝ (Fin (k + n)) |
          WithLp.toLp 2 (splitLeft p.ofLp) ∈ B ∧
          WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (WithLp.toLp 2 (splitLeft p.ofLp))}} := by
    rw [← isDefinableEuclidean_iff]
    exact hDomE
  have hpair : D.IsDefinableEuclideanMap
      {p : EuclideanSpace ℝ (Fin (k + n)) |
        WithLp.toLp 2 (splitLeft p.ofLp) ∈ B ∧
        WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (WithLp.toLp 2 (splitLeft p.ofLp))}
      (fun p ↦ WithLp.toLp 2 (Fin.append (splitLeft p.ofLp)
        (φ (WithLp.toLp 2 (splitLeft p.ofLp)) (WithLp.toLp 2 (splitRight p.ofLp))).ofLp)) := by
    rw [isDefinableEuclideanMap_iff]
    rw [isDefinableEuclideanMap_iff] at hφ'
    exact IsDefinableMap.append (IsDefinableMap.splitLeft hDom_def) hφ'
  refine (hχ'.comp hpair fun p ⟨htB, hxDom⟩ ↦ ?_).congr fun _ _ ↦ by
    simp only [Function.comp_apply, splitLeft_append, splitRight_append, WithLp.toLp_ofLp]
  simp only [mem_ofPred_eq, splitLeft_append, splitRight_append, WithLp.toLp_ofLp]
  exact ⟨htB, hmaps _ htB hxDom⟩

/-- Composing a `D`-definable Euclidean map family `φ` on the left with a single `D`-definable
Euclidean map `r` on `U` yields a `D`-definable Euclidean map family `t ↦ r ∘ φ t`. -/
theorem comp_of_isDefinableEuclideanMap {U : Set (EuclideanSpace ℝ (Fin l))}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {r : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hr : D.IsDefinableEuclideanMap U r) (hφ : D.IsDefinableEuclideanMapFamily B Dom φ)
    (hmaps : ∀ t ∈ B, Set.MapsTo (φ t) (Dom t) U) :
    D.IsDefinableEuclideanMapFamily B Dom (fun t ↦ r ∘ φ t) := by
  have hφ' := isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap.mp hφ
  rw [isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap]
  exact hr.comp hφ' fun _ ⟨htB, hxDom⟩ ↦ hmaps _ htB hxDom

/-- Inverse-family definability for `IsDefinableEuclideanMapFamily`: if each `φ t` (`t ∈ B`) maps
`Dom t` bijectively onto `Cod t` with inverse `ψ t` on `Cod t`, then `ψ` is also a `D`-definable
Euclidean map family on `Cod`. -/
theorem inv_of_bijOn {Cod : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin m))}
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hφ : D.IsDefinableEuclideanMapFamily B Dom φ)
    (hbij : ∀ t ∈ B, Set.BijOn (φ t) (Dom t) (Cod t))
    (hψ : ∀ t ∈ B, ∀ y ∈ Cod t, ψ t y ∈ Dom t ∧ φ t (ψ t y) = y) :
    D.IsDefinableEuclideanMapFamily B Cod ψ := by
  rw [isDefinableEuclideanMapFamily_iff, isDefinableEuclideanFamily_iff] at hφ ⊢
  have huniv := IsDefinable.univ D (k + (m + n))
  have hR := IsDefinableMap.splitRight (D := D) (p := k) (n := m + n) huniv
  have hswapR := IsDefinableMap.append
    ((IsDefinableMap.splitRight (IsDefinable.univ D (m + n))).comp hR (mapsTo_univ _ _))
    ((IsDefinableMap.splitLeft (IsDefinable.univ D (m + n))).comp hR (mapsTo_univ _ _))
  have hswap := IsDefinableMap.append (IsDefinableMap.splitLeft huniv) hswapR
  refine (hφ.preimage_map hswap).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_univ, true_and, Function.comp_apply, splitLeft_append,
    splitRight_append]
  refine and_congr_right fun htB ↦ ?_
  set t := WithLp.toLp 2 (splitLeft z)
  set y := WithLp.toLp 2 (splitLeft (splitRight z))
  refine ⟨fun ⟨hxDom, hyφ⟩ ↦ ?_, fun ⟨hyCod, hxψ⟩ ↦
    ⟨hxψ ▸ (hψ t htB y hyCod).1, hxψ ▸ (hψ t htB y hyCod).2.symm⟩⟩
  have hyCod : y ∈ Cod t := hyφ.symm ▸ (hbij t htB).mapsTo hxDom
  exact ⟨hyCod, (hbij t htB).injOn hxDom (hψ t htB y hyCod).1
    (by rw [← hyφ, (hψ t htB y hyCod).2])⟩

/-- Specialization of `IsDefinableEuclideanMapFamily.inv_of_bijOn` to
`Function.invFunOn (φ t) (Dom t)`. -/
theorem invFunOn_of_bijOn {Cod : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin m))}
    (hφ : D.IsDefinableEuclideanMapFamily B Dom φ)
    (hbij : ∀ t ∈ B, Set.BijOn (φ t) (Dom t) (Cod t)) :
    D.IsDefinableEuclideanMapFamily B Cod (fun t ↦ Function.invFunOn (φ t) (Dom t)) :=
  hφ.inv_of_bijOn hbij fun t ht _ hy ↦
    ⟨Function.invFunOn_mem ((hbij t ht).surjOn hy), (hbij t ht).invOn_invFunOn.2 hy⟩

end IsDefinableEuclideanMapFamily

/-! ### Definable Real-Parameterized Families of Sets -/

private lemma mem_image_toLp_fin_one_iff {B : Set ℝ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ (fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' B ↔ v 0 ∈ B :=
  ⟨by rintro ⟨t, htB, rfl⟩; exact htB, fun hv ↦ ⟨v 0, hv, by ext i; fin_cases i; rfl⟩⟩

/-- An `ℝ`-indexed family `(Z t)_{t ∈ B}` of subsets of `EuclideanSpace ℝ (Fin n)` is definable in
`D` if the corresponding `1`-parameter Euclidean family over `{WithLp.toLp 2 ![t] | t ∈ B}` is
`D`-definable. -/
def IsDefinableRealFamily (D : OMinimalStructure) {n : ℕ} (B : Set ℝ)
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  D.IsDefinableEuclideanFamily ((fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' B) (fun v ↦ Z (v 0))

/-- Definitional equation for `Real.OMinimalStructure.IsDefinableRealFamily`. -/
lemma isDefinableRealFamily_def (D : OMinimalStructure) {n : ℕ} (B : Set ℝ)
    (Z : ℝ → Set (EuclideanSpace ℝ (Fin n))) :
    D.IsDefinableRealFamily B Z =
      D.IsDefinableEuclideanFamily ((fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' B) (fun v ↦ Z (v 0)) := by
  rfl

/-- Characterization of `Real.OMinimalStructure.IsDefinableRealFamily`. -/
@[simp, grind =] lemma isDefinableRealFamily_iff {D : OMinimalStructure} {n : ℕ}
    {B : Set ℝ} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))} :
    D.IsDefinableRealFamily B Z ↔
      D.IsDefinableEuclideanFamily ((fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' B) (fun v ↦ Z (v 0)) :=
  Iff.rfl

/-- Coordinate total-space characterization of `Real.OMinimalStructure.IsDefinableRealFamily`. -/
lemma isDefinableRealFamily_iff_isDefinable {D : OMinimalStructure} {n : ℕ}
    {B : Set ℝ} {Z : ℝ → Set (EuclideanSpace ℝ (Fin n))} :
    D.IsDefinableRealFamily B Z ↔
      D.IsDefinable {z : Fin (1 + n) → ℝ |
        splitLeft z 0 ∈ B ∧ WithLp.toLp 2 (splitRight z) ∈ Z (splitLeft z 0)} := by
  rw [isDefinableRealFamily_iff, isDefinableEuclideanFamily_iff]
  refine iff_of_eq (congrArg D.IsDefinable (Set.ext fun z ↦ ?_))
  simp only [mem_ofPred_eq, mem_image_toLp_fin_one_iff]

namespace IsDefinableRealFamily

variable {D : OMinimalStructure} {n : ℕ} {B B' : Set ℝ}
  {Z Z₁ Z₂ : ℝ → Set (EuclideanSpace ℝ (Fin n))}

/-- The total space `{(t, x) | t ∈ B ∧ x ∈ Z t}` of a `D`-definable real family is `D`-definable
in `Fin (1 + n) → ℝ`. -/
theorem totalSpace (hZ : D.IsDefinableRealFamily B Z) :
    D.IsDefinable {p : Fin (1 + n) → ℝ |
      splitLeft p 0 ∈ B ∧ WithLp.toLp 2 (splitRight p) ∈ Z (splitLeft p 0)} :=
  isDefinableRealFamily_iff_isDefinable.mp hZ

/-- Every fiber `Z t` (`t ∈ B`) of a `D`-definable real family is `D`-definable. -/
theorem fiber (hZ : D.IsDefinableRealFamily B Z) (t : ℝ) (ht : t ∈ B) :
    D.IsDefinableEuclidean (Z t) :=
  IsDefinableEuclideanFamily.fiber hZ (WithLp.toLp 2 ![t]) ⟨t, ht, rfl⟩

/-- If every fiber `Z t` (`t ∈ B`) of a `D`-definable real family is nonempty, then the parameter
set `B` is `D`-definable in `Fin 1 → ℝ`. -/
theorem definable_param (hZ : D.IsDefinableRealFamily B Z) (hne : ∀ t ∈ B, (Z t).Nonempty) :
    D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ B} := by
  have hB := IsDefinableEuclideanFamily.definable_base hZ fun v hv ↦
    hne (v 0) (mem_image_toLp_fin_one_iff.mp hv)
  rw [isDefinableEuclidean_iff] at hB
  refine hB.of_eq (Set.ext fun v ↦ ?_)
  simp only [mem_ofPred_eq, mem_image_toLp_fin_one_iff]

/-- A constant real-parameterized family `t ↦ M` over a definable parameter set `B ⊆ ℝ` with `M`
Euclidean definable is a `D`-definable real family. -/
theorem const (hB : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ B})
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : D.IsDefinableEuclidean M) :
    D.IsDefinableRealFamily B (fun _ ↦ M) := by
  rw [isDefinableRealFamily_iff_isDefinable]
  rw [isDefinableEuclidean_iff] at hM
  exact (hB.prod hM).of_eq (Set.ext fun _ ↦ Iff.rfl)

/-- Transport of `IsDefinableRealFamily` under fiberwise equality on `B`. -/
theorem congr (hZ : D.IsDefinableRealFamily B Z₁) (hEq : ∀ t ∈ B, Z₁ t = Z₂ t) :
    D.IsDefinableRealFamily B Z₂ :=
  IsDefinableEuclideanFamily.congr hZ fun v hv ↦ hEq (v 0) (mem_image_toLp_fin_one_iff.mp hv)

/-- Restriction of a `D`-definable real family to a `D`-definable parameter subset `B' ⊆ B`. -/
theorem mono (hZ : D.IsDefinableRealFamily B Z)
    (hB' : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ B'}) (hsub : B' ⊆ B) :
    D.IsDefinableRealFamily B' Z := by
  refine IsDefinableEuclideanFamily.mono hZ ?_ fun _ hv ↦
    mem_image_toLp_fin_one_iff.mpr (hsub (mem_image_toLp_fin_one_iff.mp hv))
  rw [isDefinableEuclidean_iff]
  refine hB'.of_eq (Set.ext fun v ↦ ?_)
  simp only [mem_ofPred_eq, mem_image_toLp_fin_one_iff]

/-- Fiberwise intersection of two `D`-definable real families over `B`. -/
theorem inter (hZ₁ : D.IsDefinableRealFamily B Z₁) (hZ₂ : D.IsDefinableRealFamily B Z₂) :
    D.IsDefinableRealFamily B (fun t ↦ Z₁ t ∩ Z₂ t) :=
  IsDefinableEuclideanFamily.inter hZ₁ hZ₂

/-- Fiberwise union of two `D`-definable real families over `B`. -/
theorem union (hZ₁ : D.IsDefinableRealFamily B Z₁) (hZ₂ : D.IsDefinableRealFamily B Z₂) :
    D.IsDefinableRealFamily B (fun t ↦ Z₁ t ∪ Z₂ t) :=
  IsDefinableEuclideanFamily.union hZ₁ hZ₂

/-- Fiberwise difference of two `D`-definable real families over `B`. -/
theorem sdiff (hZ₁ : D.IsDefinableRealFamily B Z₁) (hZ₂ : D.IsDefinableRealFamily B Z₂) :
    D.IsDefinableRealFamily B (fun t ↦ Z₁ t \ Z₂ t) :=
  IsDefinableEuclideanFamily.sdiff hZ₁ hZ₂

end IsDefinableRealFamily

/-! ### Definable Real-Parameterized Map Families -/

/-- An `ℝ`-indexed family of Euclidean maps `(φ t : Dom t → ℝ^m)_{t ∈ B}` is definable in `D` if
the corresponding `1`-parameter Euclidean map family over `{WithLp.toLp 2 ![t] | t ∈ B}` is
`D`-definable. -/
def IsDefinableRealMapFamily (D : OMinimalStructure) {n m : ℕ} (B : Set ℝ)
    (Dom : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  D.IsDefinableEuclideanMapFamily ((fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' B)
    (fun v ↦ Dom (v 0)) (fun v ↦ φ (v 0))

/-- Definitional equation for `Real.OMinimalStructure.IsDefinableRealMapFamily`. -/
lemma isDefinableRealMapFamily_def (D : OMinimalStructure) {n m : ℕ} (B : Set ℝ)
    (Dom : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    D.IsDefinableRealMapFamily B Dom φ =
      D.IsDefinableEuclideanMapFamily ((fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' B)
        (fun v ↦ Dom (v 0)) (fun v ↦ φ (v 0)) := by rfl

/-- Characterization of `Real.OMinimalStructure.IsDefinableRealMapFamily`. -/
@[simp, grind =] lemma isDefinableRealMapFamily_iff {D : OMinimalStructure} {n m : ℕ}
    {B : Set ℝ} {Dom : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    D.IsDefinableRealMapFamily B Dom φ ↔
      D.IsDefinableEuclideanMapFamily ((fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' B)
        (fun v ↦ Dom (v 0)) (fun v ↦ φ (v 0)) := Iff.rfl

/-- Coordinate graph characterization of `Real.OMinimalStructure.IsDefinableRealMapFamily`. -/
lemma isDefinableRealMapFamily_iff_isDefinable {D : OMinimalStructure} {n m : ℕ}
    {B : Set ℝ} {Dom : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    D.IsDefinableRealMapFamily B Dom φ ↔
      D.IsDefinable {z : Fin (1 + (n + m)) → ℝ |
        splitLeft z 0 ∈ B ∧
        WithLp.toLp 2 (splitLeft (splitRight z)) ∈ Dom (splitLeft z 0) ∧
        WithLp.toLp 2 (splitRight (splitRight z)) =
          φ (splitLeft z 0) (WithLp.toLp 2 (splitLeft (splitRight z)))} := by
  rw [isDefinableRealMapFamily_iff, isDefinableEuclideanMapFamily_iff,
    isDefinableEuclideanFamily_iff]
  refine iff_of_eq (congrArg D.IsDefinable (Set.ext fun z ↦ ?_))
  simp only [mem_ofPred_eq, mem_image_toLp_fin_one_iff]

/-- Uncurrying equivalence for `Real.OMinimalStructure.IsDefinableRealMapFamily`: `(φ t)_{t ∈ B}`
is a `D`-definable real map family if and only if `(t, x) ↦ φ t x` is a `D`-definable Euclidean
map on `{p : EuclideanSpace ℝ (Fin (1 + n)) | splitLeft p.ofLp 0 ∈ B ∧
WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (splitLeft p.ofLp 0)}`. -/
lemma isDefinableRealMapFamily_iff_isDefinableEuclideanMap {D : OMinimalStructure} {n m : ℕ}
    {B : Set ℝ} {Dom : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    D.IsDefinableRealMapFamily B Dom φ ↔
      D.IsDefinableEuclideanMap
        {p : EuclideanSpace ℝ (Fin (1 + n)) |
          splitLeft p.ofLp 0 ∈ B ∧
          WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (splitLeft p.ofLp 0)}
        (fun p ↦ φ (splitLeft p.ofLp 0) (WithLp.toLp 2 (splitRight p.ofLp))) := by
  rw [isDefinableRealMapFamily_iff, isDefinableEuclideanMapFamily_iff_isDefinableEuclideanMap]
  refine iff_of_eq (congrArg (fun S ↦ D.IsDefinableEuclideanMap S _) (Set.ext fun p ↦ ?_))
  simp only [mem_ofPred_eq, mem_image_toLp_fin_one_iff]

namespace IsDefinableRealMapFamily

variable {D : OMinimalStructure} {n l m : ℕ} {B B' : Set ℝ}
  {Dom Dom' : ℝ → Set (EuclideanSpace ℝ (Fin n))}
  {φ ψ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Every fiber map `φ t` (`t ∈ B`) of a `D`-definable real map family is a `D`-definable
Euclidean map on `Dom t`. -/
theorem fiber (hφ : D.IsDefinableRealMapFamily B Dom φ) (t : ℝ) (ht : t ∈ B) :
    D.IsDefinableEuclideanMap (Dom t) (φ t) :=
  IsDefinableEuclideanMapFamily.fiber hφ (WithLp.toLp 2 ![t]) ⟨t, ht, rfl⟩

/-- View a `D`-definable real map family `(φ t)_{t ∈ B}` as a single `D`-definable Euclidean map
on `{p : EuclideanSpace ℝ (Fin (1 + n)) | splitLeft p.ofLp 0 ∈ B ∧
WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (splitLeft p.ofLp 0)}`. -/
theorem isDefinableEuclideanMap (hφ : D.IsDefinableRealMapFamily B Dom φ) :
    D.IsDefinableEuclideanMap
      {p : EuclideanSpace ℝ (Fin (1 + n)) |
        splitLeft p.ofLp 0 ∈ B ∧
        WithLp.toLp 2 (splitRight p.ofLp) ∈ Dom (splitLeft p.ofLp 0)}
      (fun p ↦ φ (splitLeft p.ofLp 0) (WithLp.toLp 2 (splitRight p.ofLp))) :=
  isDefinableRealMapFamily_iff_isDefinableEuclideanMap.mp hφ

/-- The domain family `Dom` of a `D`-definable real map family over `B` is a `D`-definable real
family over `B`. -/
theorem definable_dom (hφ : D.IsDefinableRealMapFamily B Dom φ) :
    D.IsDefinableRealFamily B Dom :=
  IsDefinableEuclideanMapFamily.definable_dom hφ

/-- Transport of `IsDefinableRealMapFamily` under fiberwise `Set.EqOn`. -/
theorem congr (hφ : D.IsDefinableRealMapFamily B Dom φ)
    (hEq : ∀ t ∈ B, Set.EqOn (φ t) (ψ t) (Dom t)) :
    D.IsDefinableRealMapFamily B Dom ψ :=
  IsDefinableEuclideanMapFamily.congr hφ fun v hv ↦ hEq (v 0) (mem_image_toLp_fin_one_iff.mp hv)

/-- Restriction of a `D`-definable real map family to a `D`-definable real subfamily
`Dom' t ⊆ Dom t` over `B' ⊆ B`. -/
theorem mono (hφ : D.IsDefinableRealMapFamily B Dom φ)
    (hDom' : D.IsDefinableRealFamily B' Dom')
    (hB' : B' ⊆ B) (hsub : ∀ t ∈ B', Dom' t ⊆ Dom t) :
    D.IsDefinableRealMapFamily B' Dom' φ :=
  IsDefinableEuclideanMapFamily.mono hφ hDom'
    (fun _ hv ↦ mem_image_toLp_fin_one_iff.mpr (hB' (mem_image_toLp_fin_one_iff.mp hv)))
    (fun v hv ↦ hsub (v 0) (mem_image_toLp_fin_one_iff.mp hv))

/-- Restricting a single `D`-definable Euclidean map `r` on `U` to a `D`-definable real family of
subsets `Dom t ⊆ U` (`t ∈ B`) yields a `D`-definable real map family. -/
theorem of_isDefinableEuclideanMap (hDom : D.IsDefinableRealFamily B Dom)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hr : D.IsDefinableEuclideanMap U r) (hsub : ∀ t ∈ B, Dom t ⊆ U) :
    D.IsDefinableRealMapFamily B Dom (fun _ ↦ r) :=
  IsDefinableEuclideanMapFamily.of_isDefinableEuclideanMap hDom hr
    (fun v hv ↦ hsub (v 0) (mem_image_toLp_fin_one_iff.mp hv))

/-- The constant identity map family `t ↦ fun x ↦ x` on a `D`-definable real family `Dom` over
`B` is a `D`-definable real map family. -/
theorem id (hDom : D.IsDefinableRealFamily B Dom) :
    D.IsDefinableRealMapFamily B Dom (fun _ x ↦ x) :=
  IsDefinableEuclideanMapFamily.id hDom

/-- Fiberwise composition `t ↦ χ t ∘ φ t` of two `D`-definable real map families over `B` with
`Set.MapsTo (φ t) (Dom t) (Cod t)` is a `D`-definable real map family. -/
theorem comp {Cod : ℝ → Set (EuclideanSpace ℝ (Fin l))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {χ : ℝ → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hχ : D.IsDefinableRealMapFamily B Cod χ)
    (hφ : D.IsDefinableRealMapFamily B Dom φ)
    (hmaps : ∀ t ∈ B, Set.MapsTo (φ t) (Dom t) (Cod t)) :
    D.IsDefinableRealMapFamily B Dom (fun t ↦ χ t ∘ φ t) :=
  IsDefinableEuclideanMapFamily.comp hχ hφ
    (fun v hv ↦ hmaps (v 0) (mem_image_toLp_fin_one_iff.mp hv))

/-- Composing a `D`-definable real map family `φ` on the left with a single `D`-definable
Euclidean map `r` on `U` yields a `D`-definable real map family `t ↦ r ∘ φ t`. -/
theorem comp_of_isDefinableEuclideanMap {U : Set (EuclideanSpace ℝ (Fin l))}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {r : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    (hr : D.IsDefinableEuclideanMap U r) (hφ : D.IsDefinableRealMapFamily B Dom φ)
    (hmaps : ∀ t ∈ B, Set.MapsTo (φ t) (Dom t) U) :
    D.IsDefinableRealMapFamily B Dom (fun t ↦ r ∘ φ t) :=
  IsDefinableEuclideanMapFamily.comp_of_isDefinableEuclideanMap hr hφ
    (fun v hv ↦ hmaps (v 0) (mem_image_toLp_fin_one_iff.mp hv))

/-- Inverse-family definability for `IsDefinableRealMapFamily`: if each `φ t` (`t ∈ B`) maps
`Dom t` bijectively onto `Cod t` with inverse `ψ t` on `Cod t`, then `ψ` is also a `D`-definable
real map family on `Cod`. -/
theorem inv_of_bijOn {Cod : ℝ → Set (EuclideanSpace ℝ (Fin m))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hφ : D.IsDefinableRealMapFamily B Dom φ)
    (hbij : ∀ t ∈ B, Set.BijOn (φ t) (Dom t) (Cod t))
    (hψ : ∀ t ∈ B, ∀ y ∈ Cod t, ψ t y ∈ Dom t ∧ φ t (ψ t y) = y) :
    D.IsDefinableRealMapFamily B Cod ψ :=
  IsDefinableEuclideanMapFamily.inv_of_bijOn hφ
    (fun v hv ↦ hbij (v 0) (mem_image_toLp_fin_one_iff.mp hv))
    (fun v hv ↦ hψ (v 0) (mem_image_toLp_fin_one_iff.mp hv))

/-- Specialization of `IsDefinableRealMapFamily.inv_of_bijOn` to
`Function.invFunOn (φ t) (Dom t)`. -/
theorem invFunOn_of_bijOn {Cod : ℝ → Set (EuclideanSpace ℝ (Fin m))}
    (hφ : D.IsDefinableRealMapFamily B Dom φ)
    (hbij : ∀ t ∈ B, Set.BijOn (φ t) (Dom t) (Cod t)) :
    D.IsDefinableRealMapFamily B Cod (fun t ↦ Function.invFunOn (φ t) (Dom t)) :=
  hφ.inv_of_bijOn hbij fun t ht _ hy ↦
    ⟨Function.invFunOn_mem ((hbij t ht).surjOn hy), (hbij t ht).invOn_invFunOn.2 hy⟩

end IsDefinableRealMapFamily

/-! ### Positive and Negative Family Witnesses -/

/-- The varying `1`-parameter family of Euclidean spheres `t ↦ Metric.sphere 0 t` over
`Set.Ioi (0 : ℝ)` is `D`-definable in every o-minimal structure `D` on `ℝ`. -/
theorem isDefinableRealFamily_sphere (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableRealFamily (Set.Ioi (0 : ℝ))
      (fun t ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) t) := by
  rw [isDefinableRealFamily_iff_isDefinable]
  let P : MvPolynomial (Fin (1 + n)) ℝ :=
    (∑ i : Fin n, (MvPolynomial.X (Fin.natAdd 1 i)) ^ 2) - (MvPolynomial.X 0) ^ 2
  refine ((IsDefinable.const_lt_coord D 0 (0 : Fin (1 + n))).inter
    (IsDefinable.poly_zero D P)).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, Metric.mem_sphere, dist_zero_right, map_sub,
    map_sum, map_pow, MvPolynomial.eval_X, sub_eq_zero, P]
  have hL0 : splitLeft z 0 = z 0 := rfl
  rw [hL0]
  refine and_congr_right fun ht0 ↦ ?_
  have hnorm : ‖WithLp.toLp 2 (splitRight z)‖ ^ 2 = ∑ i : Fin n, z (Fin.natAdd 1 i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (splitRight z))
  exact ((sq_eq_sq₀ (norm_nonneg _) ht0.le).symm.trans (by rw [hnorm])).symm

/-- Positive non-vacuity witness: there exists an o-minimal structure on `ℝ` (namely
`Real.semialgebraicOMinimalStructure`) in which the varying family of circles
`t ↦ Metric.sphere 0 t` over `(0, ∞)` is a definable real family. -/
theorem exists_isDefinableRealFamily_sphere :
    ∃ D : OMinimalStructure,
      D.IsDefinableRealFamily (Set.Ioi (0 : ℝ))
        (fun t ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) t) :=
  ⟨semialgebraicOMinimalStructure, isDefinableRealFamily_sphere _ 2⟩

/-- The scaling deformation family `t ↦ (fun x ↦ t • x)` on `EuclideanSpace ℝ (Fin n)` over
`Set.univ` is `D`-definable in every o-minimal structure `D` on `ℝ`. -/
theorem isDefinableRealMapFamily_smul (D : OMinimalStructure) (n : ℕ) :
    D.IsDefinableRealMapFamily Set.univ (fun _ : ℝ ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
      (fun t (x : EuclideanSpace ℝ (Fin n)) ↦ t • x) := by
  rw [isDefinableRealMapFamily_iff_isDefinable]
  have hcoord : ∀ i : Fin n, D.IsDefinable {z : Fin (1 + (n + n)) → ℝ |
      z (Fin.natAdd 1 (Fin.natAdd n i)) =
        z 0 * z (Fin.natAdd 1 (Fin.castAdd n i))} := fun i ↦ by
    let P : MvPolynomial (Fin (1 + (n + n))) ℝ :=
      MvPolynomial.X (Fin.natAdd 1 (Fin.natAdd n i)) -
        MvPolynomial.X 0 * MvPolynomial.X (Fin.natAdd 1 (Fin.castAdd n i))
    refine (IsDefinable.poly_zero D P).of_eq (Set.ext fun z ↦ ?_)
    simp [P, sub_eq_zero]
  refine (IsDefinable.iInter_fin hcoord).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_iInter, mem_ofPred_eq, mem_univ, true_and]
  have h0 : splitLeft z 0 = z 0 := rfl
  rw [h0]
  have heq : (WithLp.toLp 2 (splitRight (splitRight z)) =
      z 0 • WithLp.toLp 2 (splitLeft (splitRight z))) ↔
      ∀ i : Fin n, z (Fin.natAdd 1 (Fin.natAdd n i)) =
        z 0 * z (Fin.natAdd 1 (Fin.castAdd n i)) := by
    constructor
    · intro h i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
      simpa [splitLeft, splitRight] using hi
    · intro h
      ext i
      simpa [splitLeft, splitRight] using h i
  exact heq.symm

/-- Positive non-vacuity witness for map families: in `Real.semialgebraicOMinimalStructure`, the
scaling map family `t ↦ (fun x ↦ t • x)` is definable on `Set.univ`. -/
theorem exists_isDefinableRealMapFamily_smul :
    ∃ D : OMinimalStructure,
      D.IsDefinableRealMapFamily Set.univ
        (fun _ : ℝ ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
        (fun t (x : EuclideanSpace ℝ (Fin 2)) ↦ t • x) :=
  ⟨semialgebraicOMinimalStructure, isDefinableRealMapFamily_smul _ 2⟩

/-- Negative witness: a family containing the integer lattice `{x | x 0 ∈ ℤ}` as a fiber over
`0 ∈ B` is not a `D`-definable real family in any o-minimal structure `D`. -/
theorem not_isDefinableRealFamily_intCast (D : OMinimalStructure) {B : Set ℝ} (h0 : (0 : ℝ) ∈ B) :
    ¬ D.IsDefinableRealFamily B
      (fun _ : ℝ ↦ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)}) :=
  fun h ↦ not_isDefinableEuclidean_intCast D (h.fiber 0 h0)

/-- Negative witness with definable fibers: even though every singleton fiber `{WithLp.toLp 2
![Real.sin t]}` is definable, the family `t ↦ {WithLp.toLp 2 ![Real.sin t]}` over `Set.univ` is
not a `D`-definable real family in any o-minimal structure `D`. -/
theorem not_isDefinableRealFamily_singleton_sin (D : OMinimalStructure) :
    ¬ D.IsDefinableRealFamily Set.univ
      (fun t : ℝ ↦ ({WithLp.toLp 2 ![Real.sin t]} : Set (EuclideanSpace ℝ (Fin 1)))) := by
  intro h
  have htot := h.totalSpace
  have hsin : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.sin (x 0)) := by
    rw [isDefinableFun_iff]
    refine htot.of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_ofPred_eq, mem_univ, true_and, mem_singleton_iff]
    have hinit : Fin.init z = splitLeft z := funext fun i ↦ by fin_cases i; rfl
    have hlast : z (Fin.last 1) = splitRight z 0 := rfl
    rw [hinit, hlast]
    exact ⟨fun heq ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq,
      fun heq ↦ by ext i; fin_cases i; exact heq⟩
  exact not_isDefinableFun_sin D hsin

/-- Negative map-family witness: even though every fiber map `x ↦ WithLp.toLp 2 ![Real.sin t]` is
a constant definable map, the real-parameterized map family
`t ↦ fun _ ↦ WithLp.toLp 2 ![Real.sin t]` is not `D`-definable in any o-minimal structure `D`. -/
theorem not_isDefinableRealMapFamily_sin (D : OMinimalStructure) :
    ¬ D.IsDefinableRealMapFamily Set.univ
      (fun _ : ℝ ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
      (fun t (_ : EuclideanSpace ℝ (Fin 1)) ↦ WithLp.toLp 2 ![Real.sin t]) := by
  intro h
  have hmap := isDefinableRealMapFamily_iff_isDefinableEuclideanMap.mp h
  have hcoord : D.IsDefinableEuclideanFun (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x ↦ Real.sin (x 0)) := by
    have hinj : D.IsDefinableEuclideanMap (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun x ↦ WithLp.toLp 2 ![x 0, 0]) := by
      refine IsDefinableEuclideanMap.of_coord (IsDefinableEuclidean.univ D 1) fun i ↦ ?_
      fin_cases i
      · exact IsDefinableEuclideanFun.coord (IsDefinableEuclidean.univ D 1) 0
      · exact IsDefinableEuclideanFun.const (IsDefinableEuclidean.univ D 1) 0
    have hcomp := (hmap.comp hinj fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩).coord 0
    refine hcomp.congr fun x _ ↦ ?_
    simp [splitLeft]
  exact not_isDefinableEuclideanFun_sin D hcoord

end OMinimalStructure

end Real

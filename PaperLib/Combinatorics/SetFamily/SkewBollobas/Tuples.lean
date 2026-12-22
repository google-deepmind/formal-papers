module

public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Defs

/-!
# Skew and Weak Bollobás Tuple Systems of Sets and Subspaces

This module introduces tuple-valued Bollobás systems for finite sets and vector-space submodules,
together with their rank characterization, invariance under partially injective linear maps,
coordinate-span bridges from set systems, and separation witnesses under standard Lean axioms:

1. **Weak Bollobás set-tuple systems**: `Finset.IsWeakBollobasTuple` over a preordered index type
   `ι` and slot type `κ`, ordered-slot equivalence `Finset.isWeakBollobasTuple_iff_lt`,
   strictly monotone pullbacks, and index injectivity over linear orders.
2. **Dimension criterion for supremum independence**: `Submodule.iSupIndep_iff_finrank_iSup_eq_sum`
   over any division ring `F` in finite dimension.
3. **Additional pair bridges on `Defs` predicates**: `Submodule.IsSkewBollobasSystem.map_of_injOn`
   and `Finset.IsOrderedSkewBollobas.submodule_span`.
4. **Skew and weak Bollobás subspace-tuple systems**: `Submodule.IsSkewBollobasTuple` and
   `Submodule.IsWeakBollobasTuple`, their invariance APIs (`map_of_injOn`, `comp_strictMono`,
   `inj`), the implication `Submodule.IsSkewBollobasTuple.isWeakBollobasTuple`, the coordinate-span
   bridge `Finset.IsWeakBollobasTuple.submodule_span`, and the separation witness
   `Submodule.exists_isWeakBollobasTuple_not_isSkewBollobasTuple`.

## Main declarations

- `Finset.IsWeakBollobasTuple`, `Finset.isWeakBollobasTuple_def`,
  `Finset.isWeakBollobasTuple_iff`, `Finset.isWeakBollobasTuple_iff_lt`,
  `Finset.IsWeakBollobasTuple.pairwise_disjoint`,
  `Finset.IsWeakBollobasTuple.exists_not_disjoint`,
  `Finset.IsWeakBollobasTuple.comp_strictMono`, `Finset.IsWeakBollobasTuple.inj`
- `Submodule.iSupIndep_iff_finrank_iSup_eq_sum`
- `Submodule.IsSkewBollobasSystem.map_of_injOn`, `Finset.IsOrderedSkewBollobas.submodule_span`
- `Submodule.IsSkewBollobasTuple`, `Submodule.isSkewBollobasTuple_def`,
  `Submodule.isSkewBollobasTuple_iff`, `Submodule.IsSkewBollobasTuple.iSupIndep`,
  `Submodule.IsSkewBollobasTuple.exists_lt_not_disjoint`,
  `Submodule.IsSkewBollobasTuple.comp_strictMono`,
  `Submodule.IsSkewBollobasTuple.map_of_injOn`, `Submodule.IsSkewBollobasTuple.inj`
- `Submodule.IsWeakBollobasTuple`, `Submodule.isWeakBollobasTuple_def`,
  `Submodule.isWeakBollobasTuple_iff`, `Submodule.isWeakBollobasTuple_iff_lt`,
  `Submodule.IsWeakBollobasTuple.iSupIndep`,
  `Submodule.IsWeakBollobasTuple.exists_ne_not_disjoint`,
  `Submodule.IsWeakBollobasTuple.comp_strictMono`, `Submodule.IsWeakBollobasTuple.inj`,
  `Submodule.IsSkewBollobasTuple.isWeakBollobasTuple`,
  `Finset.IsWeakBollobasTuple.submodule_span`
- `Submodule.exists_isWeakBollobasTuple_not_isSkewBollobasTuple`

## References

* Zhiyi Liu, Lihua Feng, Tingzeng Wu, *Bollobás-type inequalities for subspaces via weight
  invariance*, arXiv:2603.25007 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section WeakBollobasTuple

variable {α ι κ : Type*} [Preorder ι]

/-- An indexed family `(A i)_{i ∈ ι}` of `κ`-tuples of finite subsets of `α` is a *weak Bollobás
system* if the components `(A i p)_{p ∈ κ}` are pairwise disjoint for each `i`, and for all `i < j`
there exist distinct indices `p ≠ q` with `¬ Disjoint (A i p) (A j q)`. -/
def IsWeakBollobasTuple (A : ι → κ → Finset α) : Prop :=
  (∀ i, Pairwise fun p q ↦ Disjoint (A i p) (A i q)) ∧
    ∀ ⦃i j : ι⦄, i < j → ∃ p q, p ≠ q ∧ ¬ Disjoint (A i p) (A j q)

/-- Definitional unfolding of `Finset.IsWeakBollobasTuple`. -/
lemma isWeakBollobasTuple_def (A : ι → κ → Finset α) :
    IsWeakBollobasTuple A =
      ((∀ i, Pairwise fun p q ↦ Disjoint (A i p) (A i q)) ∧
        ∀ ⦃i j : ι⦄, i < j → ∃ p q, p ≠ q ∧ ¬ Disjoint (A i p) (A j q)) :=
  propext Iff.rfl

/-- Characterization of `Finset.IsWeakBollobasTuple`. -/
@[simp, grind =]
lemma isWeakBollobasTuple_iff {A : ι → κ → Finset α} :
    IsWeakBollobasTuple A ↔
      (∀ i, Pairwise fun p q ↦ Disjoint (A i p) (A i q)) ∧
        ∀ ⦃i j : ι⦄, i < j → ∃ p q, p ≠ q ∧ ¬ Disjoint (A i p) (A j q) :=
  Iff.rfl

/-- Componentwise disjointness within each tuple of a weak Bollobás family. -/
lemma IsWeakBollobasTuple.pairwise_disjoint {A : ι → κ → Finset α}
    (h : IsWeakBollobasTuple A) (i : ι) :
    Pairwise fun p q ↦ Disjoint (A i p) (A i q) :=
  h.1 i

/-- Cross-intersection witness for distinct ordered indices in a weak Bollobás tuple family. -/
lemma IsWeakBollobasTuple.exists_not_disjoint {A : ι → κ → Finset α}
    (h : IsWeakBollobasTuple A) {i j : ι} (hij : i < j) :
    ∃ p q, p ≠ q ∧ ¬ Disjoint (A i p) (A j q) :=
  h.2 hij

/-- Over a linear order `κ'`, `Finset.IsWeakBollobasTuple` is equivalent to the ordered-pair
disjunction `∃ p q, p < q ∧ (¬ Disjoint (A i p) (A j q) ∨ ¬ Disjoint (A i q) (A j p))`. -/
theorem isWeakBollobasTuple_iff_lt {κ' : Type*} [LinearOrder κ'] {A : ι → κ' → Finset α} :
    IsWeakBollobasTuple A ↔
      (∀ i, Pairwise fun p q ↦ Disjoint (A i p) (A i q)) ∧
        ∀ ⦃i j : ι⦄, i < j →
          ∃ p q, p < q ∧ (¬ Disjoint (A i p) (A j q) ∨ ¬ Disjoint (A i q) (A j p)) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ⟨fun h hij ↦ ?_, fun h hij ↦ ?_⟩
  · obtain ⟨p, q, hpq, hnd⟩ := h hij
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ⟨p, q, hlt, Or.inl hnd⟩
    · exact ⟨q, p, hgt, Or.inr hnd⟩
  · obtain ⟨p, q, hpq, hnd | hnd⟩ := h hij
    · exact ⟨p, q, hpq.ne, hnd⟩
    · exact ⟨q, p, hpq.ne', hnd⟩

/-- Pulling back a weak Bollobás tuple family along a strictly monotone map preserves
`Finset.IsWeakBollobasTuple`. -/
theorem IsWeakBollobasTuple.comp_strictMono {ι' : Type*} [Preorder ι']
    {A : ι → κ → Finset α} (h : IsWeakBollobasTuple A)
    {e : ι' → ι} (he : StrictMono e) :
    IsWeakBollobasTuple (A ∘ e) :=
  ⟨fun i ↦ h.pairwise_disjoint (e i), fun _ _ hij ↦ h.exists_not_disjoint (he hij)⟩

/-- Over a linear order, any weak Bollobás tuple family is injective on indices. -/
theorem IsWeakBollobasTuple.inj {ι' : Type*} [LinearOrder ι']
    {A : ι' → κ → Finset α} (h : IsWeakBollobasTuple A) :
    Function.Injective A := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨p, q, hpq, hnd⟩ := h.exists_not_disjoint hlt
    rw [hij] at hnd
    exact False.elim (hnd (h.pairwise_disjoint j hpq))
  · rfl
  · obtain ⟨p, q, hpq, hnd⟩ := h.exists_not_disjoint hgt
    rw [← hij] at hnd
    exact False.elim (hnd (h.pairwise_disjoint i hpq))

end WeakBollobasTuple

end Finset

namespace Submodule

section RankCharacterization

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Over a division ring `F`, a finite family of submodules `A : κ → Submodule F V` inside a
finite-dimensional space is supremum-independent if and only if the dimension of `⨆ ℓ, A ℓ`
equals the sum of the dimensions of `A ℓ`. -/
theorem iSupIndep_iff_finrank_iSup_eq_sum [FiniteDimensional F V] {κ : Type*} [Fintype κ]
    (A : κ → Submodule F V) :
    iSupIndep A ↔ Module.finrank F ↥(⨆ ℓ, A ℓ) = ∑ ℓ, Module.finrank F (A ℓ) := by
  classical
  let f : DirectSum κ (fun ℓ ↦ ↥(A ℓ)) →ₗ[F] ↥(⨆ ℓ, A ℓ) :=
    (DirectSum.coeLinearMap A).codRestrict (⨆ ℓ, A ℓ) fun x ↦ by
      have hx : DirectSum.coeLinearMap A x ∈ LinearMap.range (DirectSum.coeLinearMap A) :=
        LinearMap.mem_range_self _ x
      rwa [DirectSum.range_coeLinearMap] at hx
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← DirectSum.range_coeLinearMap] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have hfin_ds :
      Module.finrank F (DirectSum κ (fun ℓ ↦ ↥(A ℓ))) = ∑ ℓ, Module.finrank F (A ℓ) := by
    rw [(DirectSum.linearEquivFunOnFintype F κ fun ℓ ↦ ↥(A ℓ)).finrank_eq,
      Module.finrank_pi_fintype]
  have : Module.Finite F (DirectSum κ fun ℓ ↦ ↥(A ℓ)) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype F κ fun ℓ ↦ ↥(A ℓ)).symm
  have hfin_ker :
      Module.finrank F ↥(⨆ ℓ, A ℓ) + Module.finrank F (LinearMap.ker f) =
        ∑ ℓ, Module.finrank F (A ℓ) := by
    have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
    have hdim := LinearMap.finrank_range_add_finrank_ker f
    rwa [hr, finrank_top, hfin_ds] at hdim
  have hinj_eq :
      Function.Injective f ↔ Module.finrank F ↥(⨆ ℓ, A ℓ) = ∑ ℓ, Module.finrank F (A ℓ) := by
    rw [← LinearMap.ker_eq_bot, ← finrank_eq_zero]
    omega
  rw [← hinj_eq, iSupIndep_iff_dfinsupp_lsum_injective]
  constructor <;> intro h x y hxy
  · exact h (congrArg Subtype.val hxy)
  · exact h (Subtype.ext hxy)

end RankCharacterization

section SkewSystemMap

variable {F V W ι : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Preorder ι]

/-- Mapping a skew Bollobás subspace system by a linear map `T : V →ₗ[F] W` that is injective
on every `A i ⊔ B i` preserves `Submodule.IsSkewBollobasSystem`. -/
theorem IsSkewBollobasSystem.map_of_injOn {A B : ι → Submodule F V} (h : IsSkewBollobasSystem A B)
    (T : V →ₗ[F] W) (hT : ∀ i, Set.InjOn T ((A i ⊔ B i : Submodule F V) : Set V)) :
    IsSkewBollobasSystem (fun i ↦ (A i).map T) (fun i ↦ (B i).map T) := by
  refine isSkewBollobasSystem_iff.2 ⟨fun i ↦ ?_, fun i j hij hdisj ↦ ?_⟩
  · rw [disjoint_iff]
    refine le_bot_iff.mp fun w ⟨⟨a, ha, haw⟩, ⟨b, hb, hbw⟩⟩ ↦ ?_
    have hab : a = b :=
      hT i (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb) (haw.trans hbw.symm)
    have ha_bot : a ∈ A i ⊓ B i := ⟨ha, hab ▸ hb⟩
    rw [disjoint_iff.mp (h.disjoint i)] at ha_bot
    rw [← haw, (Submodule.mem_bot F).mp ha_bot, map_zero]
    rfl
  · refine h.not_disjoint hij ?_
    rw [disjoint_iff, eq_bot_iff] at hdisj ⊢
    intro v hv
    have hTv0 : T v = 0 := hdisj ⟨⟨v, hv.1, rfl⟩, ⟨v, hv.2, rfl⟩⟩
    exact hT i (Submodule.mem_sup_left hv.1) (A i ⊔ B i).zero_mem (hTv0.trans (map_zero T).symm)

end SkewSystemMap

section SkewAndWeakBollobasTuples

variable {F V ι κ : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Preorder ι]

/-- An indexed family `(A i)_{i ∈ ι}` of `κ`-tuples of submodules of `V` over a preordered index
type `ι` and preordered slot type `κ` is a *skew Bollobás system* if the components `(A i ℓ)_{ℓ}`
are `iSupIndep` for each `i`, and for all `i < j` there exist slots `p < q` with
`¬ Disjoint (A i p) (A j q)`. -/
def IsSkewBollobasTuple [Preorder κ] (A : ι → κ → Submodule F V) : Prop :=
  (∀ i, iSupIndep (A i)) ∧ ∀ ⦃i j : ι⦄, i < j → ∃ p q, p < q ∧ ¬ Disjoint (A i p) (A j q)

/-- Definitional unfolding of `Submodule.IsSkewBollobasTuple`. -/
lemma isSkewBollobasTuple_def [Preorder κ] (A : ι → κ → Submodule F V) :
    IsSkewBollobasTuple A =
      ((∀ i, iSupIndep (A i)) ∧
        ∀ ⦃i j : ι⦄, i < j → ∃ p q, p < q ∧ ¬ Disjoint (A i p) (A j q)) :=
  propext Iff.rfl

/-- Characterization of `Submodule.IsSkewBollobasTuple`. -/
@[simp, grind =]
lemma isSkewBollobasTuple_iff [Preorder κ] {A : ι → κ → Submodule F V} :
    IsSkewBollobasTuple A ↔
      (∀ i, iSupIndep (A i)) ∧
        ∀ ⦃i j : ι⦄, i < j → ∃ p q, p < q ∧ ¬ Disjoint (A i p) (A j q) :=
  Iff.rfl

/-- Componentwise supremum independence in a skew Bollobás tuple family of submodules. -/
lemma IsSkewBollobasTuple.iSupIndep [Preorder κ] {A : ι → κ → Submodule F V}
    (h : IsSkewBollobasTuple A) (i : ι) : iSupIndep (A i) :=
  h.1 i

/-- Ordered cross-intersection witness in a skew Bollobás tuple family of submodules. -/
lemma IsSkewBollobasTuple.exists_lt_not_disjoint [Preorder κ] {A : ι → κ → Submodule F V}
    (h : IsSkewBollobasTuple A) {i j : ι} (hij : i < j) :
    ∃ p q, p < q ∧ ¬ Disjoint (A i p) (A j q) :=
  h.2 hij

/-- Pulling back a skew Bollobás tuple family of submodules along a strictly monotone index map
preserves `Submodule.IsSkewBollobasTuple`. -/
theorem IsSkewBollobasTuple.comp_strictMono [Preorder κ] {ι' : Type*} [Preorder ι']
    {A : ι → κ → Submodule F V} (h : IsSkewBollobasTuple A)
    {e : ι' → ι} (he : StrictMono e) :
    IsSkewBollobasTuple (A ∘ e) :=
  ⟨fun i ↦ h.iSupIndep (e i), fun _ _ hij ↦ h.exists_lt_not_disjoint (he hij)⟩

/-- Mapping a skew Bollobás tuple family of submodules by a linear map `T : V →ₗ[F] W` injective
on every `⨆ ℓ, A i ℓ` preserves `Submodule.IsSkewBollobasTuple`. -/
theorem IsSkewBollobasTuple.map_of_injOn [Preorder κ] {W : Type*} [AddCommGroup W] [Module F W]
    {A : ι → κ → Submodule F V} (h : IsSkewBollobasTuple A)
    (T : V →ₗ[F] W) (hT : ∀ i, Set.InjOn T ((⨆ ℓ, A i ℓ : Submodule F V) : Set V)) :
    IsSkewBollobasTuple (fun i ℓ ↦ (A i ℓ).map T) := by
  classical
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum ℓ hℓ
    have h_ex : ∀ k : κ, ∃ u : V, (k ∈ s → u ∈ A i k ∧ T u = v k) := fun k ↦ by
      by_cases hk : k ∈ s
      · obtain ⟨x, hx, hxT⟩ := Submodule.mem_map.mp (hv k hk)
        exact ⟨x, fun _ ↦ ⟨hx, hxT⟩⟩
      · exact ⟨0, fun hk' ↦ False.elim (hk hk')⟩
    choose u hu using h_ex
    have hsum_in : (∑ k ∈ s, u k) ∈ ((⨆ k, A i k : Submodule F V) : Set V) :=
      Submodule.sum_mem _ fun k hk ↦ Submodule.mem_iSup_of_mem k (hu k hk).1
    have hTsum : T (∑ k ∈ s, u k) = T 0 := by
      rw [map_sum, map_zero]
      calc ∑ k ∈ s, T (u k) = ∑ k ∈ s, v k := Finset.sum_congr rfl fun k hk ↦ (hu k hk).2
      _ = 0 := hsum
    have hsum0 : ∑ k ∈ s, u k = 0 :=
      hT i hsum_in (⨆ k, A i k).zero_mem hTsum
    have hu_eq : u ℓ = 0 :=
      (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (h.iSupIndep i) s u
        (fun k hk ↦ (hu k hk).1) hsum0 ℓ hℓ
    calc v ℓ = T (u ℓ) := (hu ℓ hℓ).2.symm
    _ = 0 := by rw [hu_eq, map_zero]
  · obtain ⟨p, q, hpq, hnd⟩ := h.exists_lt_not_disjoint hij
    refine ⟨p, q, hpq, fun hdisj ↦ hnd ?_⟩
    rw [disjoint_iff, eq_bot_iff] at hdisj ⊢
    intro v ⟨hv₁, hv₂⟩
    have hTv0 : T v = 0 := hdisj ⟨⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩
    exact hT i (Submodule.mem_iSup_of_mem p hv₁) (⨆ ℓ, A i ℓ).zero_mem
      (hTv0.trans (map_zero T).symm)

/-- Over a linear order `ι'`, any skew Bollobás tuple family of submodules is injective on
indices. -/
theorem IsSkewBollobasTuple.inj [Preorder κ] {ι' : Type*} [LinearOrder ι']
    {A : ι' → κ → Submodule F V} (h : IsSkewBollobasTuple A) :
    Function.Injective A := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨p, q, hpq, hnd⟩ := h.exists_lt_not_disjoint hlt
    rw [hij] at hnd
    exact False.elim (hnd ((h.iSupIndep j).pairwiseDisjoint hpq.ne))
  · rfl
  · obtain ⟨p, q, hpq, hnd⟩ := h.exists_lt_not_disjoint hgt
    rw [← hij] at hnd
    exact False.elim (hnd ((h.iSupIndep i).pairwiseDisjoint hpq.ne))

/-- An indexed family `(A i)_{i ∈ ι}` of `κ`-tuples of submodules of `V` is a *weak Bollobás
system* if the components `(A i ℓ)_{ℓ}` are `iSupIndep` for each `i`, and for all `i < j` there
exist distinct slots `p ≠ q` with `¬ Disjoint (A i p) (A j q)`. -/
def IsWeakBollobasTuple (A : ι → κ → Submodule F V) : Prop :=
  (∀ i, iSupIndep (A i)) ∧ ∀ ⦃i j : ι⦄, i < j → ∃ p q, p ≠ q ∧ ¬ Disjoint (A i p) (A j q)

/-- Definitional unfolding of `Submodule.IsWeakBollobasTuple`. -/
lemma isWeakBollobasTuple_def (A : ι → κ → Submodule F V) :
    IsWeakBollobasTuple A =
      ((∀ i, iSupIndep (A i)) ∧
        ∀ ⦃i j : ι⦄, i < j → ∃ p q, p ≠ q ∧ ¬ Disjoint (A i p) (A j q)) :=
  propext Iff.rfl

/-- Characterization of `Submodule.IsWeakBollobasTuple`. -/
@[simp, grind =]
lemma isWeakBollobasTuple_iff {A : ι → κ → Submodule F V} :
    IsWeakBollobasTuple A ↔
      (∀ i, iSupIndep (A i)) ∧
        ∀ ⦃i j : ι⦄, i < j → ∃ p q, p ≠ q ∧ ¬ Disjoint (A i p) (A j q) :=
  Iff.rfl

/-- Over a linear order `κ'`, `Submodule.IsWeakBollobasTuple` is equivalent to the ordered-pair
disjunction `∃ p q, p < q ∧ (¬ Disjoint (A i p) (A j q) ∨ ¬ Disjoint (A i q) (A j p))`. -/
theorem isWeakBollobasTuple_iff_lt {κ' : Type*} [LinearOrder κ'] {A : ι → κ' → Submodule F V} :
    IsWeakBollobasTuple A ↔
      (∀ i, iSupIndep (A i)) ∧
        ∀ ⦃i j : ι⦄, i < j →
          ∃ p q, p < q ∧ (¬ Disjoint (A i p) (A j q) ∨ ¬ Disjoint (A i q) (A j p)) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ⟨fun h hij ↦ ?_, fun h hij ↦ ?_⟩
  · obtain ⟨p, q, hpq, hnd⟩ := h hij
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ⟨p, q, hlt, Or.inl hnd⟩
    · exact ⟨q, p, hgt, Or.inr hnd⟩
  · obtain ⟨p, q, hpq, hnd | hnd⟩ := h hij
    · exact ⟨p, q, hpq.ne, hnd⟩
    · exact ⟨q, p, hpq.ne', hnd⟩

/-- Componentwise supremum independence in a weak Bollobás tuple family of submodules. -/
lemma IsWeakBollobasTuple.iSupIndep {A : ι → κ → Submodule F V}
    (h : IsWeakBollobasTuple A) (i : ι) : iSupIndep (A i) :=
  h.1 i

/-- Cross-intersection witness in a weak Bollobás tuple family of submodules. -/
lemma IsWeakBollobasTuple.exists_ne_not_disjoint {A : ι → κ → Submodule F V}
    (h : IsWeakBollobasTuple A) {i j : ι} (hij : i < j) :
    ∃ p q, p ≠ q ∧ ¬ Disjoint (A i p) (A j q) :=
  h.2 hij

/-- Pulling back a weak Bollobás tuple family of submodules along a strictly monotone index map
preserves `Submodule.IsWeakBollobasTuple`. -/
theorem IsWeakBollobasTuple.comp_strictMono {ι' : Type*} [Preorder ι']
    {A : ι → κ → Submodule F V} (h : IsWeakBollobasTuple A)
    {e : ι' → ι} (he : StrictMono e) :
    IsWeakBollobasTuple (A ∘ e) :=
  ⟨fun i ↦ h.iSupIndep (e i), fun _ _ hij ↦ h.exists_ne_not_disjoint (he hij)⟩

/-- Over a linear order `ι'`, any weak Bollobás tuple family of submodules is injective on
indices. -/
theorem IsWeakBollobasTuple.inj {ι' : Type*} [LinearOrder ι']
    {A : ι' → κ → Submodule F V} (h : IsWeakBollobasTuple A) :
    Function.Injective A := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨p, q, hpq, hnd⟩ := h.exists_ne_not_disjoint hlt
    rw [hij] at hnd
    exact False.elim (hnd ((h.iSupIndep j).pairwiseDisjoint hpq))
  · rfl
  · obtain ⟨p, q, hpq, hnd⟩ := h.exists_ne_not_disjoint hgt
    rw [← hij] at hnd
    exact False.elim (hnd ((h.iSupIndep i).pairwiseDisjoint hpq))

/-- Every skew Bollobás tuple family of submodules is a weak Bollobás tuple family. -/
theorem IsSkewBollobasTuple.isWeakBollobasTuple [Preorder κ] {A : ι → κ → Submodule F V}
    (h : IsSkewBollobasTuple A) : IsWeakBollobasTuple A :=
  ⟨h.iSupIndep, fun _ _ hij ↦
    let ⟨p, q, hpq, hnd⟩ := h.exists_lt_not_disjoint hij
    ⟨p, q, hpq.ne, hnd⟩⟩

end SkewAndWeakBollobasTuples

section SeparationWitness

/-- Non-vacuous witness separating `Submodule.IsWeakBollobasTuple` from
`Submodule.IsSkewBollobasTuple` over any division ring `F` in `Fin 2 → F`: the pairs
`(⊥, span {e₀})` and `(span {e₀}, ⊥)` form a weak Bollobás tuple system
(`A 0 1 ⊓ A 1 0 = span {e₀}`), yet fail the ordered skew condition `A 0 0 ⊓ A 1 1 ≠ ⊥`. -/
theorem exists_isWeakBollobasTuple_not_isSkewBollobasTuple (F : Type*) [DivisionRing F] :
    ∃ A : Fin 2 → Fin 2 → Submodule F (Fin 2 → F),
      IsWeakBollobasTuple A ∧ ¬ IsSkewBollobasTuple A := by
  let L : Submodule F (Fin 2 → F) := Submodule.span F {Pi.single (0 : Fin 2) (1 : F)}
  let A : Fin 2 → Fin 2 → Submodule F (Fin 2 → F) :=
    fun i p ↦ match i, p with
      | 0, 1 => L
      | 1, 0 => L
      | _, _ => ⊥
  refine ⟨A, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun hskew ↦ ?_⟩
  · fin_cases i
    · rw [iSupIndep_pair (by decide : (0 : Fin 2) ≠ 1) (fun k ↦ by fin_cases k <;> simp)]
      exact disjoint_bot_left
    · rw [iSupIndep_pair (by decide : (0 : Fin 2) ≠ 1) (fun k ↦ by fin_cases k <;> simp)]
      exact disjoint_bot_right
  · have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    refine ⟨1, 0, by decide, fun hdisj ↦ ?_⟩
    have hL : L = ⊥ := disjoint_self.mp hdisj
    have hx0 : Pi.single (0 : Fin 2) (1 : F) ∈ (⊥ : Submodule F (Fin 2 → F)) :=
      hL ▸ Submodule.subset_span (Set.mem_singleton _)
    have hx : (Pi.single (0 : Fin 2) (1 : F) : Fin 2 → F) 0 = 0 := by
      simpa using congrFun ((Submodule.mem_bot F).mp hx0) 0
    simp at hx
  · obtain ⟨p, q, hpq, hnd⟩ := hskew.exists_lt_not_disjoint (by decide : (0 : Fin 2) < 1)
    have hp : p = 0 := by omega
    have hq : q = 1 := by omega
    subst hp hq
    exact hnd disjoint_bot_left

end SeparationWitness

end Submodule

namespace Finset

section CoordinateSpanBridge

variable {F V α ι κ : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Preorder ι]

/-- Embedding an ordered skew Bollobás set-pair family `(A i, B i)` along a `Module.Basis α F V`
into coordinate-spanned submodules produces a `Submodule.IsSkewBollobasSystem` family. -/
theorem IsOrderedSkewBollobas.submodule_span
    (b : Module.Basis α F V) {A B : ι → Finset α} (h : IsOrderedSkewBollobas A B) :
    Submodule.IsSkewBollobasSystem
      (fun i ↦ Submodule.span F (b '' (A i : Set α)))
      (fun i ↦ Submodule.span F (b '' (B i : Set α))) := by
  classical
  refine Submodule.isSkewBollobasSystem_iff.2 ⟨fun i ↦ ?_, fun i j hij hdisj ↦ ?_⟩
  · exact b.linearIndependent.disjoint_span_image (Finset.disjoint_coe.mpr (h.disjoint i))
  · obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp (h.not_disjoint hij)
    have hbx : b x ∈ Submodule.span F (b '' (A i : Set α)) ⊓
        Submodule.span F (b '' (B j : Set α)) :=
      ⟨Submodule.subset_span (Set.mem_image_of_mem b hxA),
        Submodule.subset_span (Set.mem_image_of_mem b hxB)⟩
    rw [disjoint_iff.mp hdisj] at hbx
    exact b.ne_zero x ((Submodule.mem_bot F).mp hbx)

/-- Embedding a weak Bollobás set-tuple family along a `Module.Basis α F V` into
coordinate-spanned submodules produces a `Submodule.IsWeakBollobasTuple` family. -/
theorem IsWeakBollobasTuple.submodule_span
    (b : Module.Basis α F V) {A : ι → κ → Finset α} (h : IsWeakBollobasTuple A) :
    Submodule.IsWeakBollobasTuple
      (fun i ℓ ↦ Submodule.span F (b '' (A i ℓ : Set α))) := by
  classical
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum ℓ hℓ
    have hmem_span : ∀ k ∈ s,
        v k ∈ Submodule.span F (Set.range (fun p : (A i k : Set α) ↦ b p.val)) := by
      intro k hk
      simpa [Set.image_eq_range] using hv k hk
    choose c hc using fun k hk ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hmem_span k hk)
    let ctot : α →₀ F := ∑ k ∈ s.attach, (c k.val k.property).mapDomain Subtype.val
    have hctot_sum : (Finsupp.linearCombination F b) ctot = 0 := by
      have h1 : ∀ k (hk : k ∈ s),
          (Finsupp.linearCombination F b) ((c k hk).mapDomain Subtype.val) = v k := by
        intro k hk
        rw [Finsupp.linearCombination_mapDomain]
        exact hc k hk
      rw [map_sum]
      calc ∑ k ∈ s.attach,
            (Finsupp.linearCombination F b) ((c k.val k.property).mapDomain Subtype.val)
        _ = ∑ k ∈ s.attach, v k.val := Finset.sum_congr rfl fun k _ ↦ h1 k.val k.property
        _ = ∑ k ∈ s, v k := Finset.sum_attach s v
        _ = 0 := hsum
    have hctot_zero : ctot = 0 := b.linearIndependent (hctot_sum.trans (map_zero _).symm)
    have hcell : c ℓ hℓ = 0 := by
      ext ⟨x, hx⟩
      have hx_eval : ctot x = 0 := by rw [hctot_zero]; rfl
      have hsum_apply : ∀ (t : Finset ↥s) (g : ↥s → α →₀ F),
          (∑ k ∈ t, g k) x = ∑ k ∈ t, g k x := fun t g ↦ by
        induction t using Finset.induction with
        | empty => simp
        | insert a t ha _ => simp [Finset.sum_insert ha]
      have hsum_eval : ctot x = (c ℓ hℓ) ⟨x, hx⟩ := by
        dsimp [ctot]
        rw [hsum_apply, Finset.sum_eq_single ⟨ℓ, hℓ⟩]
        · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective (c ℓ hℓ) ⟨x, hx⟩
        · intro k _ hk_ne
          by_cases hmem : x ∈ (A i k.val : Set α)
          · have hdisj : Disjoint (A i k.val) (A i ℓ) :=
              h.pairwise_disjoint i (fun h_eq ↦ hk_ne (Subtype.ext h_eq))
            exact False.elim (Finset.disjoint_left.mp hdisj hmem hx)
          · rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨y, rfl⟩
            exact hmem y.property
        · intro hnot
          exact False.elim (hnot (Finset.mem_attach s ⟨ℓ, hℓ⟩))
      rw [← hsum_eval, hx_eval]
      rfl
    have hvℓ : v ℓ = (Finsupp.linearCombination F fun p : (A i ℓ : Set α) ↦ b p.val) (c ℓ hℓ) :=
      (hc ℓ hℓ).symm
    rw [hvℓ, hcell, map_zero]
  · obtain ⟨p, q, hpq, hnd⟩ := h.exists_not_disjoint hij
    obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hnd
    refine ⟨p, q, hpq, fun hdisj ↦ ?_⟩
    have hbx : b x ∈ Submodule.span F (b '' (A i p : Set α)) ⊓
        Submodule.span F (b '' (A j q : Set α)) :=
      ⟨Submodule.subset_span (Set.mem_image_of_mem b hx₁),
        Submodule.subset_span (Set.mem_image_of_mem b hx₂)⟩
    rw [disjoint_iff.mp hdisj] at hbx
    exact b.ne_zero x ((Submodule.mem_bot F).mp hbx)

end CoordinateSpanBridge

end Finset

module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Duality
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Ribbon
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Symmetric

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset

/-!
# Power-Series Realization of Quasisymmetric Functions and the Fundamental Basis

This module constructs the formal power-series realization `NSym.QSymSeries R` of quasisymmetric
functions inside `MvPowerSeries ℕ+ R` over any commutative semiring $R$, bridges it via
`NSym.qsymEquivSeries` to `NSym.QSym R`, embeds bounded-degree symmetric power series
`NSym.symSeriesSubalgebra R` strictly inside `NSym.qsymSeriesSubalgebra R`, and develops Gessel's
fundamental basis $\{F_\alpha\}$ together with partial-sum sets, the reversal-complement
involution $\omega$, product-topology chain expansions, and Möbius inversion under standard Lean
axioms.

## Main declarations

- `NSym.parikhComp`, `NSym.parikhComp_eq_iff`, `NSym.parikhComp_eq_iff_exists_orderIso`.
- `NSym.bddPowerSeriesSubalgebra`, `NSym.IsQuasisymmetricSeries`, `NSym.qsymSeriesSubalgebra`,
  `NSym.QSymSeries`, `NSym.qsymMonomial`, `NSym.hasSum_qsymMonomial`, `NSym.qsymEquivSeries`,
  `NSym.basisQSymMonomial`, `NSym.symSeriesSubalgebra`, `NSym.completeHomogQSym`,
  `NSym.hasSum_completeHomogQSym`, `NSym.elemSymmQSym`,
  `NSym.qsymMonomial_one_two_notMem_symSeriesSubalgebra`.
- `NSym.compPartialSums`, `NSym.compsOfWeightEquivPowerset`, `NSym.compPartialSums_coarsens_iff`,
  `NSym.compOmega`, `NSym.fundamentalQSymSeries`, `NSym.hasSum_fundamentalQSymSeries`,
  `NSym.qsymMonomial_eq_sum_fundamentalQSymSeries`, `NSym.basisQSymFundamental`.

## References

* Darij Grinberg, *Dual immaculate creation operators and a dendriform algebra structure on the
  quasisymmetric functions*, arXiv:1410.0079 (2014) (source licensed under CC0 1.0).
-/

public section

namespace NSym

open Finset
open scoped MvPowerSeries.WithPiTopology

/-! ### 1. Parikh Composition on `ℕ+ →₀ ℕ` -/

/-- Parikh strong composition recording positive exponents of `m` along `m.support.sort (· ≤ ·)`. -/
def parikhComp (m : ℕ+ →₀ ℕ) : List ℕ+ := (m.support.sort (· ≤ ·)).map fun x ↦ (m x).toPNat'

theorem parikhComp_def (m : ℕ+ →₀ ℕ) :
    (parikhComp m).map PNat.val = (m.support.sort (· ≤ ·)).map m := by
  rw [parikhComp, List.map_map]; exact List.map_congr_left fun x hx ↦ PNat.toPNat'_coe <|
    Nat.pos_of_ne_zero <| Finsupp.mem_support_iff.mp <| (m.support.mem_sort _).mp hx

@[simp, grind =] theorem parikhComp_zero : parikhComp 0 = [] := by simp [parikhComp]

@[simp, grind =] theorem length_parikhComp (m : ℕ+ →₀ ℕ) :
    (parikhComp m).length = m.support.card := by simp [parikhComp]

@[simp, grind =] theorem parikhComp_eq_nil_iff {m : ℕ+ →₀ ℕ} : parikhComp m = [] ↔ m = 0 := by
  rw [← List.length_eq_zero_iff, length_parikhComp, card_eq_zero, Finsupp.support_eq_empty]

@[simp, grind =] theorem compWeight_parikhComp (m : ℕ+ →₀ ℕ) :
    compWeight (parikhComp m) = m.degree := by
  rw [compWeight_def, parikhComp_def, Finsupp.degree_apply, ← Multiset.sum_coe,
    ← Multiset.map_coe, Finset.sort_eq, Finset.sum]

private lemma getElem_parikhComp_val (m : ℕ+ →₀ ℕ) (k : ℕ) (hk : k < m.support.card) :
    ((parikhComp m)[k]'(by simp [hk])).val = m (m.support.orderEmbOfFin rfl ⟨k, hk⟩) := by
  simp only [parikhComp, List.getElem_map, Finset.orderEmbOfFin_apply]
  exact PNat.toPNat'_coe <| Nat.pos_of_ne_zero <|
    Finsupp.mem_support_iff.mp (m.support.orderEmbOfFin_mem rfl ⟨k, hk⟩)

private lemma sum_single_apply_of_injective {ι : Type*} [Fintype ι] {f : ι → ℕ+}
    (hf : Function.Injective f) (c : ι → ℕ) (i : ι) :
    (∑ k : ι, Finsupp.single (f k) (c k)) (f i) = c i := by
  rw [sum_apply, sum_eq_single i (fun j _ hj ↦ Finsupp.single_eq_of_ne
    (hf.ne hj.symm)) (fun h ↦ absurd (mem_univ i) h), Finsupp.single_eq_same]

private lemma support_sum_single_pos {ι : Type*} [Fintype ι] {f : ι → ℕ+}
    (hf : Function.Injective f) {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    (∑ k : ι, Finsupp.single (f k) (c k)).support = univ.image f := by
  ext x; simp only [Finsupp.mem_support_iff, mem_image, mem_univ, true_and]
  exact ⟨(fun hx ↦ by
      by_contra hne; push Not at hne
      refine hx ?_; rw [sum_apply]
      exact sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne (hne k).symm),
    fun ⟨i, hi⟩ ↦ hi ▸ (sum_single_apply_of_injective hf c i).symm ▸ (hc i).ne'⟩

@[simp] theorem parikhComp_sum_single {α : List ℕ+} (f : Fin α.length ↪o ℕ+) :
    parikhComp (∑ k : Fin α.length, Finsupp.single (f k) α[k.val].val) = α := by
  set m := ∑ k : Fin α.length, Finsupp.single (f k) α[k.val].val
  have hsupp : m.support = univ.image f := support_sum_single_pos f.injective fun k ↦ α[k.val].pos
  have hcard : m.support.card = α.length := by
    rw [hsupp, card_image_of_injective _ f.injective, card_fin]
  have hf : f = m.support.orderEmbOfFin hcard := m.support.orderEmbOfFin_unique' hcard fun k ↦ by
    rw [hsupp]; exact mem_image_of_mem _ (mem_univ _)
  refine List.ext_getElem (by rw [length_parikhComp, hcard]) fun k _ hk2 ↦ PNat.eq ?_
  rw [getElem_parikhComp_val m k (hcard ▸ hk2), show m.support.orderEmbOfFin rfl
    ⟨k, hcard ▸ hk2⟩ = f ⟨k, hk2⟩ by rw [hf]; simp [Finset.orderEmbOfFin_apply]]
  exact sum_single_apply_of_injective f.injective _ ⟨k, hk2⟩

/-- Unique strictly increasing variable representation when `parikhComp m = α`. -/
theorem existsUnique_orderEmb_of_parikhComp_eq {m : ℕ+ →₀ ℕ} {α : List ℕ+}
    (h : parikhComp m = α) :
    ∃! f : Fin α.length ↪o ℕ+, m = ∑ k : Fin α.length, Finsupp.single (f k) α[k.val].val := by
  have hcard : m.support.card = α.length := by rw [← length_parikhComp, h]
  refine ⟨m.support.orderEmbOfFin hcard, ?_, fun g hg ↦ m.support.orderEmbOfFin_unique' hcard
    fun k ↦ by rw [hg, support_sum_single_pos g.injective fun i ↦ α[i.val].pos]; simp⟩
  ext x; by_cases hx : x ∈ m.support
  · obtain ⟨k, hk⟩ : ∃ k : Fin α.length, m.support.orderEmbOfFin hcard k = x :=
      (by simp [hx] : x ∈ Set.range (m.support.orderEmbOfFin hcard))
    rw [← hk, sum_single_apply_of_injective (m.support.orderEmbOfFin hcard).injective]
    have hval := getElem_parikhComp_val m k.val (hcard.symm ▸ k.isLt)
    subst h; simpa [Finset.orderEmbOfFin_apply] using hval.symm
  · rw [Finsupp.notMem_support_iff.mp hx, sum_apply, eq_comm]
    exact sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun heq ↦ hx (heq ▸ by simp)

theorem parikhComp_eq_iff (m : ℕ+ →₀ ℕ) (α : List ℕ+) :
    parikhComp m = α ↔
      ∃ f : Fin α.length ↪o ℕ+, m = ∑ k : Fin α.length, Finsupp.single (f k) α[k.val].val :=
  ⟨fun h ↦ (existsUnique_orderEmb_of_parikhComp_eq h).exists,
    fun ⟨f, hf⟩ ↦ hf ▸ parikhComp_sum_single f⟩

theorem parikhComp_eq_of_orderIso {m₁ m₂ : ℕ+ →₀ ℕ} (e : ↥m₁.support ≃o ↥m₂.support)
    (he : ∀ x : ↥m₁.support, m₂ (e x) = m₁ x) : parikhComp m₁ = parikhComp m₂ := by
  have hcard : m₂.support.card = m₁.support.card := by
    simpa using (Fintype.card_congr e.toEquiv).symm
  let f : Fin m₁.support.card ↪o ℕ+ :=
    ((m₁.support.orderIsoOfFin rfl).trans e).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hf : f = m₂.support.orderEmbOfFin hcard :=
    m₂.support.orderEmbOfFin_unique' hcard fun k ↦ (e (m₁.support.orderIsoOfFin rfl k)).property
  refine List.ext_getElem (by simp [hcard]) fun k hk1 _ ↦ PNat.eq ?_
  have hk : k < m₁.support.card := by simpa using hk1
  rw [getElem_parikhComp_val m₁ k hk, getElem_parikhComp_val m₂ k (hcard.symm ▸ hk),
    show m₂.support.orderEmbOfFin rfl ⟨k, hcard.symm ▸ hk⟩ = f ⟨k, hk⟩ by
      rw [hf]; simp [Finset.orderEmbOfFin_apply]]
  exact (he (m₁.support.orderIsoOfFin rfl ⟨k, hk⟩)).symm

theorem parikhComp_eq_iff_exists_orderIso (m₁ m₂ : ℕ+ →₀ ℕ) :
    parikhComp m₁ = parikhComp m₂ ↔
      ∃ e : ↥m₁.support ≃o ↥m₂.support, ∀ x : ↥m₁.support, m₂ (e x) = m₁ x := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ parikhComp_eq_of_orderIso e he⟩
  have hcard : m₂.support.card = m₁.support.card := by
    simpa [length_parikhComp] using congrArg List.length h.symm
  refine ⟨(m₁.support.orderIsoOfFin rfl).symm.trans (m₂.support.orderIsoOfFin hcard), fun x ↦ ?_⟩
  set k := (m₁.support.orderIsoOfFin rfl).symm x
  have hx : m₁.support.orderIsoOfFin rfl k = x := OrderIso.apply_symm_apply _ x
  have hv := congrArg PNat.val (show (parikhComp m₁)[k.val]'(by simp [k.isLt]) =
    (parikhComp m₂)[k.val]'(by simp [hcard, k.isLt]) by simp [h])
  rw [getElem_parikhComp_val m₁ k.val k.isLt,
    getElem_parikhComp_val m₂ k.val (hcard.symm ▸ k.isLt)] at hv
  simpa [Finset.orderEmbOfFin_apply, ← hx] using hv.symm

/-! ### 2. Bounded-Degree, Quasisymmetric, and Symmetric Formal Power Series -/

/-- The `R`-subalgebra of `MvPowerSeries ℕ+ R` of formal power series of bounded total degree. -/
noncomputable def bddPowerSeriesSubalgebra (R : Type*) [CommSemiring R] :
    Subalgebra R (MvPowerSeries ℕ+ R) where
  carrier := {f | ∃ N : ℕ, ∀ m : ℕ+ →₀ ℕ, N < m.degree → MvPowerSeries.coeff m f = 0}
  algebraMap_mem' r := ⟨0, fun m hm ↦ by
    have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
    simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, hm0]⟩
  add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun m hm ↦ by
    rw [map_add, h₁ m (lt_of_le_of_lt (le_max_left _ _) hm),
      h₂ m (lt_of_le_of_lt (le_max_right _ _) hm), add_zero]⟩
  mul_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨N₁ + N₂, fun m hm ↦ by
    rw [MvPowerSeries.coeff_mul]; refine sum_eq_zero fun p hp ↦ ?_
    have := map_add Finsupp.degree p.1 p.2 ▸ congrArg Finsupp.degree (mem_antidiagonal.mp hp)
    rcases (by omega : N₁ < p.1.degree ∨ N₂ < p.2.degree) with h | h
    · rw [h₁ p.1 h, zero_mul]
    · rw [h₂ p.2 h, mul_zero]⟩

@[simp, grind =] theorem mem_bddPowerSeriesSubalgebra_iff {R : Type*} [CommSemiring R]
    {f : MvPowerSeries ℕ+ R} : f ∈ bddPowerSeriesSubalgebra R ↔
      ∃ N : ℕ, ∀ m : ℕ+ →₀ ℕ, N < m.degree → MvPowerSeries.coeff (R := R) m f = 0 := Iff.rfl

/-- Predicate that `f : MvPowerSeries ℕ+ R` has coefficients depending only on `parikhComp`. -/
def IsQuasisymmetricSeries {R : Type*} [CommSemiring R] (f : MvPowerSeries ℕ+ R) : Prop :=
  ∀ m₁ m₂ : ℕ+ →₀ ℕ, parikhComp m₁ = parikhComp m₂ →
    MvPowerSeries.coeff m₁ f = MvPowerSeries.coeff m₂ f

@[simp, grind =] theorem isQuasisymmetricSeries_iff {R : Type*} [CommSemiring R]
    {f : MvPowerSeries ℕ+ R} : IsQuasisymmetricSeries f ↔
      ∀ m₁ m₂ : ℕ+ →₀ ℕ, parikhComp m₁ = parikhComp m₂ →
        MvPowerSeries.coeff (R := R) m₁ f = MvPowerSeries.coeff (R := R) m₂ f := Iff.rfl

private lemma exists_perm_of_parikhComp_eq {m₁ m₂ : ℕ+ →₀ ℕ}
    (hm : parikhComp m₁ = parikhComp m₂) :
    ∃ σ : Equiv.Perm ℕ+, Finsupp.domCongr σ m₁ = m₂ ∧
      ∀ u : ℕ+ →₀ ℕ, u.support ⊆ m₁.support →
        parikhComp (Finsupp.domCongr σ u) = parikhComp u := by
  obtain ⟨e, he⟩ := (parikhComp_eq_iff_exists_orderIso m₁ m₂).mp hm
  let σ : Equiv.Perm ℕ+ := e.toEquiv.extendSubtype
  have hσ : ∀ {x : ℕ+} (hx : x ∈ m₁.support), σ x = (e ⟨x, hx⟩).val :=
    fun hx ↦ e.toEquiv.extendSubtype_apply_of_mem _ hx
  refine ⟨σ, ?_, fun u hu ↦ ?_⟩
  · ext y; obtain ⟨x, rfl⟩ := σ.surjective y
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, σ.symm_apply_apply]
    by_cases hx : x ∈ m₁.support
    · simpa [hσ hx] using (he ⟨x, hx⟩).symm
    · rw [Finsupp.notMem_support_iff.mp hx, eq_comm]
      by_contra hy; obtain ⟨z, hz⟩ := e.surjective ⟨σ x, Finsupp.mem_support_iff.mpr hy⟩
      exact hx (σ.injective ((hσ z.property).trans (congrArg Subtype.val hz)) ▸ z.property)
  · have hmem : ∀ x : ℕ+, x ∈ u.support ↔ σ x ∈ (Finsupp.domCongr σ u).support := fun x ↦ by
      simp [Finsupp.mem_support_iff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    let eu : ↥u.support ≃o ↥(Finsupp.domCongr σ u).support :=
      StrictMono.orderIsoOfSurjective (fun x ↦ ⟨σ x.val, (hmem x.val).mp x.property⟩)
        (fun a b hab ↦ by
          change σ a.val < σ b.val; rw [hσ (hu a.property), hσ (hu b.property)]
          exact e.strictMono (show
              (⟨a.val, hu a.property⟩ : ↥m₁.support) < ⟨b.val, hu b.property⟩ from hab))
        fun y ↦ ⟨⟨σ.symm y.val, (hmem _).mpr (by simpa using y.property)⟩,
          Subtype.ext (σ.apply_symm_apply y.val)⟩
    exact (parikhComp_eq_of_orderIso eu fun x ↦ by
      change (Finsupp.domCongr σ u) (σ x.val) = u x.val
      simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]).symm

/-- The `R`-subalgebra of `MvPowerSeries ℕ+ R` of bounded-degree quasisymmetric power series. -/
noncomputable def qsymSeriesSubalgebra (R : Type*) [CommSemiring R] :
    Subalgebra R (MvPowerSeries ℕ+ R) where
  carrier := {f | f ∈ bddPowerSeriesSubalgebra R ∧ IsQuasisymmetricSeries f}
  algebraMap_mem' r := ⟨(bddPowerSeriesSubalgebra R).algebraMap_mem r, fun m₁ m₂ h ↦ by
    have h0 : m₁ = 0 ↔ m₂ = 0 := by rw [← parikhComp_eq_nil_iff, h, parikhComp_eq_nil_iff]
    simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, h0]⟩
  add_mem' := fun hf hg ↦ ⟨(bddPowerSeriesSubalgebra R).add_mem hf.1 hg.1,
    fun m₁ m₂ h ↦ by rw [map_add, map_add, hf.2 m₁ m₂ h, hg.2 m₁ m₂ h]⟩
  mul_mem' := fun {f g} hf hg ↦ ⟨(bddPowerSeriesSubalgebra R).mul_mem hf.1 hg.1, fun m₁ m₂ hm ↦ by
    obtain ⟨σ, hm₁₂, hpar⟩ := exists_perm_of_parikhComp_eq hm
    let E := (Finsupp.domCongr σ : (ℕ+ →₀ ℕ) ≃+ (ℕ+ →₀ ℕ)).toEquiv
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_equiv (E.prodCongr E) (fun p ↦ ?_) fun p hp ↦ ?_
    · rw [mem_antidiagonal, mem_antidiagonal, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
      change p.1 + p.2 = m₁ ↔ Finsupp.domCongr σ p.1 + Finsupp.domCongr σ p.2 = m₂
      rw [← hm₁₂, ← map_add (Finsupp.domCongr σ), (Finsupp.domCongr σ).injective.eq_iff]
    · have hp' := mem_antidiagonal.mp hp
      have hs : ∀ {u v : ℕ+ →₀ ℕ}, u + v = m₁ → u.support ⊆ m₁.support := fun h _ hx ↦ by
        rw [← h]; exact Finsupp.mem_support_iff.mpr
          (by have := Finsupp.mem_support_iff.mp hx; simp; omega)
      change _ = MvPowerSeries.coeff (Finsupp.domCongr σ p.1) f *
        MvPowerSeries.coeff (Finsupp.domCongr σ p.2) g
      rw [hf.2 p.1 _ (hpar p.1 (hs hp')).symm,
        hg.2 p.2 _ (hpar p.2 (hs (add_comm p.2 p.1 ▸ hp'))).symm]⟩

@[simp, grind =] theorem mem_qsymSeriesSubalgebra_iff {R : Type*} [CommSemiring R]
    {f : MvPowerSeries ℕ+ R} :
    f ∈ qsymSeriesSubalgebra R ↔ f ∈ bddPowerSeriesSubalgebra R ∧ IsQuasisymmetricSeries f :=
  Iff.rfl

/-- The commutative `R`-algebra of formal quasisymmetric power series. -/
abbrev QSymSeries (R : Type*) [CommSemiring R] := ↥(qsymSeriesSubalgebra R)

/-- Monomial quasisymmetric power series $M_\alpha \in \mathrm{QSymSeries}(R)$. -/
noncomputable def qsymMonomial (R : Type*) [CommSemiring R] (α : List ℕ+) : QSymSeries R :=
  ⟨(fun m ↦ if parikhComp m = α then 1 else 0 : MvPowerSeries ℕ+ R),
    ⟨compWeight α, fun m hm ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (h ▸ compWeight_parikhComp m ▸ hm) (lt_irrefl _)⟩,
    fun m₁ m₂ h ↦ by
      change (if parikhComp m₁ = α then (1 : R) else 0) = if parikhComp m₂ = α then 1 else 0
      rw [h]⟩

theorem qsymMonomial_def (R : Type*) [CommSemiring R] (α : List ℕ+) :
    (qsymMonomial R α : MvPowerSeries ℕ+ R) = fun m ↦ if parikhComp m = α then 1 else 0 := by rfl

@[simp, grind =] theorem coeff_qsymMonomial (R : Type*) [CommSemiring R] (α : List ℕ+)
    (m : ℕ+ →₀ ℕ) : MvPowerSeries.coeff (R := R) m (qsymMonomial R α : MvPowerSeries ℕ+ R) =
      if parikhComp m = α then 1 else 0 := by rfl

@[simp] theorem qsymMonomial_nil (R : Type*) [CommSemiring R] : qsymMonomial R [] = 1 := by
  ext m; simp [MvPowerSeries.coeff_one]

private lemma prod_X_pow_eq_monomial {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → ℕ+) (e : ι → ℕ) : (∏ k ∈ s, (MvPowerSeries.X (f k) : MvPowerSeries ℕ+ R) ^ e k) =
      MvPowerSeries.monomial (∑ k ∈ s, Finsupp.single (f k) (e k)) 1 := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, ih, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul]

private lemma hasSum_of_unique_monomial {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {ι : Type*} (g : ι → ℕ+ →₀ ℕ) (F : MvPowerSeries ℕ+ R) (P : (ℕ+ →₀ ℕ) → Prop)
    [DecidablePred P] (hF : ∀ m, MvPowerSeries.coeff m F = if P m then 1 else 0)
    (huniq : ∀ m, P m → ∃! i, g i = m) (himp : ∀ i, P (g i)) :
    HasSum (fun i ↦ MvPowerSeries.monomial (g i) (1 : R)) F := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m; simp_rw [MvPowerSeries.coeff_monomial, hF m]
  by_cases hm : P m
  · obtain ⟨i₀, hi₀, hu⟩ := huniq m hm; rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    convert hasSum_single (f := fun i ↦ if m = g i then (1 : R) else 0) i₀
      (fun i hi ↦ ite_eq_right_iff.mpr fun (h : m = g i) ↦ absurd (hu i h.symm) hi) using 1
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hi₀.symm h).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm,
      show (fun i ↦ if m = g i then (1 : R) else 0) = fun _ ↦ (0 : R) from
        funext fun i ↦ ite_eq_right_iff.mpr fun (h : m = g i) ↦ absurd (h ▸ himp i) hm]
    exact hasSum_zero

theorem hasSum_qsymMonomial (R : Type*) [CommSemiring R] [TopologicalSpace R] (α : List ℕ+) :
    HasSum (fun f : Fin α.length ↪o ℕ+ ↦
        ∏ k : Fin α.length, (MvPowerSeries.X (f k) : MvPowerSeries ℕ+ R) ^ α[k.val].val)
      (qsymMonomial R α : MvPowerSeries ℕ+ R) := by
  simp_rw [prod_X_pow_eq_monomial]
  exact hasSum_of_unique_monomial _ _ (fun m ↦ parikhComp m = α) (coeff_qsymMonomial R α)
    (fun _ hm ↦ let ⟨f₀, hf₀, hu⟩ := existsUnique_orderEmb_of_parikhComp_eq hm
      ⟨f₀, hf₀.symm, fun f hf ↦ hu f hf.symm⟩) parikhComp_sum_single

private def repOrderEmb (n : ℕ) : Fin n ↪o ℕ+ where
  toFun k := k.val.succPNat
  inj' _ _ h := Fin.ext (Nat.succ.inj (congrArg PNat.val h))
  map_rel_iff' := fun {a b} ↦ by change a.val + 1 ≤ b.val + 1 ↔ a ≤ b; omega

private noncomputable def repMonomial (α : List ℕ+) : ℕ+ →₀ ℕ :=
  ∑ k : Fin α.length, Finsupp.single (repOrderEmb α.length k) α[k.val].val

private lemma parikhComp_repMonomial (α : List ℕ+) : parikhComp (repMonomial α) = α :=
  parikhComp_sum_single (repOrderEmb α.length)

private noncomputable def qsymSeriesToQSym (R : Type*) [CommSemiring R] (f : QSymSeries R) :
    QSym R :=
  Finsupp.onFinset ((range (f.property.1.choose + 1)).biUnion compsOfWeight)
    (fun α ↦ MvPowerSeries.coeff (repMonomial α) (f : MvPowerSeries ℕ+ R)) fun α hα ↦
      mem_biUnion.mpr ⟨compWeight α, mem_range.mpr (by
        by_contra hle; refine hα (f.property.1.choose_spec (repMonomial α) ?_)
        rw [← compWeight_parikhComp, parikhComp_repMonomial]; omega), mem_compsOfWeight_iff.mpr rfl⟩

/-- Canonical `R`-linear equivalence `QSym R ≃ₗ[R] QSymSeries R`. -/
noncomputable def qsymEquivSeries (R : Type*) [CommSemiring R] : QSym R ≃ₗ[R] QSymSeries R where
  toFun := Finsupp.linearCombination R (qsymMonomial R)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := qsymSeriesToQSym R
  left_inv g := by
    ext α; simp only [qsymSeriesToQSym, Finsupp.onFinset_apply, Finsupp.linearCombination_apply]
    rw [Finsupp.sum, AddSubmonoidClass.coe_finsetSum, map_sum]
    simp_rw [Subalgebra.coe_smul, map_smul, coeff_qsymMonomial, parikhComp_repMonomial, smul_eq_mul]
    by_cases hα : α ∈ g.support
    · rw [sum_eq_single α (fun β _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hα h)]; simp
    · rw [Finsupp.notMem_support_iff.mp hα, sum_eq_zero fun β hβ ↦ ?_]
      have hne : α ≠ β := fun h ↦ hα (h ▸ hβ); simp [hne]
  right_inv f := by
    ext m; simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [AddSubmonoidClass.coe_finsetSum, map_sum]
    simp_rw [Subalgebra.coe_smul, map_smul, coeff_qsymMonomial, smul_eq_mul]
    have hrep := f.property.2 m _ (parikhComp_repMonomial (parikhComp m)).symm
    by_cases hα : parikhComp m ∈ (qsymSeriesToQSym R f).support
    · rw [sum_eq_single (parikhComp m) (fun β _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hα h)]
      simp [qsymSeriesToQSym, ← hrep]
    · rw [sum_eq_zero fun β hβ ↦ by have hne : parikhComp m ≠ β := fun h ↦ hα (h ▸ hβ); simp [hne]]
      simpa [qsymSeriesToQSym, ← hrep] using (Finsupp.notMem_support_iff.mp hα).symm

@[simp] theorem qsymEquivSeries_monomialQSym (R : Type*) [CommSemiring R] (α : List ℕ+) :
    qsymEquivSeries R (monomialQSym α) = qsymMonomial R α := by
  simp [qsymEquivSeries, monomialQSym_def]

@[simp] theorem qsymEquivSeries_symm_qsymMonomial (R : Type*) [CommSemiring R] (α : List ℕ+) :
    (qsymEquivSeries R).symm (qsymMonomial R α) = monomialQSym α :=
  (qsymEquivSeries R).symm_apply_eq.mpr (qsymEquivSeries_monomialQSym R α).symm

/-- The monomial `R`-module basis $\{M_\alpha\}$ of `QSymSeries R`. -/
noncomputable def basisQSymMonomial (R : Type*) [CommSemiring R] :
    Module.Basis (List ℕ+) R (QSymSeries R) := (basisM R).map (qsymEquivSeries R)

@[simp] theorem basisQSymMonomial_apply (R : Type*) [CommSemiring R] (α : List ℕ+) :
    basisQSymMonomial R α = qsymMonomial R α := by simp [basisQSymMonomial]

/-- The `R`-subalgebra of bounded-degree symmetric formal power series. -/
noncomputable def symSeriesSubalgebra (R : Type*) [CommSemiring R] :
    Subalgebra R (MvPowerSeries ℕ+ R) :=
  bddPowerSeriesSubalgebra R ⊓ MvPowerSeries.symmetricSubalgebra ℕ+ R

@[simp, grind =] theorem mem_symSeriesSubalgebra_iff {R : Type*} [CommSemiring R]
    {f : MvPowerSeries ℕ+ R} : f ∈ symSeriesSubalgebra R ↔
      f ∈ bddPowerSeriesSubalgebra R ∧ f.IsSymmetric := by
  simp [symSeriesSubalgebra]

private lemma embDomain_eq_domCongr (σ : Equiv.Perm ℕ+) (m : ℕ+ →₀ ℕ) :
    Finsupp.embDomain σ.toEmbedding m = Finsupp.domCongr σ m := by
  ext y; obtain ⟨x, rfl⟩ := σ.surjective y
  change (Finsupp.embDomain σ.toEmbedding m) (σ.toEmbedding x) = _
  rw [Finsupp.embDomain_apply_self, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]; simp

theorem symSeriesSubalgebra_le_qsymSeriesSubalgebra (R : Type*) [CommSemiring R] :
    symSeriesSubalgebra R ≤ qsymSeriesSubalgebra R := fun f hf ↦ by
  rw [mem_symSeriesSubalgebra_iff] at hf
  refine ⟨hf.1, fun m₁ m₂ hm ↦ ?_⟩
  obtain ⟨σ, hm₁₂, _⟩ := exists_perm_of_parikhComp_eq hm
  have hren : MvPowerSeries.rename σ.toEmbedding f = f := MvPowerSeries.isSymmetric_iff.mp hf.2 σ
  rw [← hm₁₂, ← embDomain_eq_domCongr,
    ← MvPowerSeries.coeff_embDomain_rename σ.toEmbedding f m₁, hren]

/-- The $n$-th complete homogeneous symmetric series $h_n \in \mathrm{QSymSeries}(R)$. -/
noncomputable def completeHomogQSym (R : Type*) [CommSemiring R] (n : ℕ) : QSymSeries R :=
  ∑ α ∈ compsOfWeight n, qsymMonomial R α

theorem completeHomogQSym_def (R : Type*) [CommSemiring R] (n : ℕ) :
    completeHomogQSym R n = ∑ α ∈ compsOfWeight n, qsymMonomial R α := by rfl

@[simp, grind =] theorem coeff_completeHomogQSym (R : Type*) [CommSemiring R] (n : ℕ)
    (m : ℕ+ →₀ ℕ) : MvPowerSeries.coeff (R := R) m (completeHomogQSym R n : MvPowerSeries ℕ+ R) =
      if m.degree = n then 1 else 0 := by
  rw [completeHomogQSym_def, AddSubmonoidClass.coe_finsetSum, map_sum]; simp_rw [coeff_qsymMonomial]
  by_cases hm : m.degree = n
  · rw [sum_eq_single (parikhComp m) (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd (mem_compsOfWeight_iff.mpr ((compWeight_parikhComp m).trans hm)) h)]
    simp [hm]
  · simp only [hm, ↓reduceIte]; exact sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun h ↦
      absurd ((compWeight_parikhComp m).symm.trans (h.symm ▸ mem_compsOfWeight_iff.mp hα)) hm

@[simp] theorem completeHomogQSym_zero (R : Type*) [CommSemiring R] :
    completeHomogQSym R 0 = 1 := by
  rw [completeHomogQSym_def, compsOfWeight_zero, sum_singleton, qsymMonomial_nil]

theorem completeHomogQSym_mem_symSeriesSubalgebra (R : Type*) [CommSemiring R] (n : ℕ) :
    (completeHomogQSym R n : MvPowerSeries ℕ+ R) ∈ symSeriesSubalgebra R :=
  mem_symSeriesSubalgebra_iff.mpr ⟨(completeHomogQSym R n).property.1,
    MvPowerSeries.isSymmetric_iff_coeff_mapDomain.mpr fun σ m ↦ by
      simp [Finsupp.degree_mapDomain]⟩

private lemma existsUnique_monotone_tuple_of_deg {n : ℕ} {m : ℕ+ →₀ ℕ} (hm : m.degree = n) :
    ∃! f : {f : Fin n → ℕ+ // Monotone f}, ∑ k : Fin n, Finsupp.single (f.val k) 1 = m := by
  let l := m.toMultiset.sort (· ≤ ·)
  have hlen : l.length = n := by rw [Multiset.length_sort, Finsupp.card_toMultiset]; exact hm
  let f₀ : Fin n → ℕ+ := fun k ↦ l[k.val]'(hlen ▸ k.isLt)
  have hmono₀ : Monotone f₀ := fun i j hij ↦
    (Multiset.pairwise_sort m.toMultiset (· ≤ ·)).rel_get_of_le
      (a := ⟨i.val, hlen ▸ i.isLt⟩) (b := ⟨j.val, hlen ▸ j.isLt⟩) hij
  have hofFn : List.ofFn f₀ = l := List.ext_getElem (by simp [hlen]) fun k _ _ ↦ by simp [f₀]
  have htoM : ∀ {d : ℕ} (g : Fin d → ℕ+),
      Finsupp.toMultiset (∑ k : Fin d, Finsupp.single (g k) 1) = ↑(List.ofFn g) := by
    intro d; induction d with
    | zero => intro g; simp | succ d ih =>
        intro g; rw [List.ofFn_succ, ← Multiset.cons_coe, Fin.sum_univ_succ, map_add,
          Finsupp.toMultiset_single, one_smul, ih (fun i ↦ g i.succ), Multiset.singleton_add]
  refine ⟨⟨f₀, hmono₀⟩, Multiset.toFinsupp.symm.injective ?_, fun ⟨g, hg⟩ hgm ↦ Subtype.ext ?_⟩
  · change Finsupp.toMultiset _ = Finsupp.toMultiset m; rw [htoM, hofFn, Multiset.sort_eq]
  · have hperm : List.Perm (List.ofFn g) l := by
      rw [← Multiset.coe_eq_coe, ← htoM g, hgm, Multiset.sort_eq]
    have hgeq : List.ofFn g = List.ofFn f₀ := hofFn ▸
      hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
        (List.pairwise_ofFn.mpr fun _ _ hij ↦ hg hij.le)
        (Multiset.pairwise_sort m.toMultiset (· ≤ ·))
    funext k; simpa [List.getElem?_ofFn] using congrArg (fun u : List ℕ+ ↦ u[k.val]?) hgeq

theorem hasSum_completeHomogQSym (R : Type*) [CommSemiring R] [TopologicalSpace R] (n : ℕ) :
    HasSum (fun f : {f : Fin n → ℕ+ // Monotone f} ↦
        ∏ k : Fin n, (MvPowerSeries.X (f.val k) : MvPowerSeries ℕ+ R))
      (completeHomogQSym R n : MvPowerSeries ℕ+ R) := by
  have hprod (f : Fin n → ℕ+) : (∏ k : Fin n, (MvPowerSeries.X (f k) : MvPowerSeries ℕ+ R)) =
      MvPowerSeries.monomial (∑ k : Fin n, Finsupp.single (f k) 1) 1 := by
    simpa using prod_X_pow_eq_monomial (R := R) univ f (fun _ ↦ 1)
  simp_rw [hprod]
  exact hasSum_of_unique_monomial _ _ (fun m ↦ m.degree = n) (coeff_completeHomogQSym R n)
    (fun _ hm ↦ existsUnique_monotone_tuple_of_deg hm) fun _ ↦ by
      rw [map_sum]; simp_rw [Finsupp.degree_single]; simp

/-- The $n$-th elementary symmetric series $e_n = M_{(1^n)} \in \mathrm{QSymSeries}(R)$. -/
noncomputable def elemSymmQSym (R : Type*) [CommSemiring R] (n : ℕ) : QSymSeries R :=
  qsymMonomial R (List.replicate n 1)

theorem elemSymmQSym_def (R : Type*) [CommSemiring R] (n : ℕ) :
    elemSymmQSym R n = qsymMonomial R (List.replicate n 1) := by rfl

@[simp] theorem elemSymmQSym_zero (R : Type*) [CommSemiring R] : elemSymmQSym R 0 = 1 := by
  simp [elemSymmQSym_def]

private lemma parikhComp_eq_replicate_one_iff (m : ℕ+ →₀ ℕ) (n : ℕ) :
    parikhComp m = List.replicate n 1 ↔ m.support.card = n ∧ ∀ x, m x ≤ 1 := by
  refine ⟨fun h ↦ ⟨by simpa [h] using (length_parikhComp m).symm, fun x ↦ ?_⟩, fun ⟨hc, hle⟩ ↦ ?_⟩
  · by_cases hx : x ∈ m.support
    · obtain ⟨k, hk⟩ : ∃ k : Fin m.support.card, m.support.orderEmbOfFin rfl k = x :=
        (by simp [hx] : x ∈ Set.range (m.support.orderEmbOfFin rfl))
      have hv := getElem_parikhComp_val m k.val k.isLt
      have hrep : ((parikhComp m)[k.val]'(by simp [k.isLt])).val = 1 := by simp [h]
      rw [hk] at hv; omega
    · rw [Finsupp.notMem_support_iff.mp hx]; exact Nat.zero_le 1
  · refine List.ext_getElem (by simp [hc]) fun k hk1 _ ↦ PNat.eq ?_
    have hk : k < m.support.card := by simpa using hk1
    rw [getElem_parikhComp_val m k hk, List.getElem_replicate]
    have hmem := m.support.orderEmbOfFin_mem rfl ⟨k, hk⟩
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    have := hle (m.support.orderEmbOfFin rfl ⟨k, hk⟩)
    change m (m.support.orderEmbOfFin rfl ⟨k, hk⟩) = 1; omega

theorem elemSymmQSym_mem_symSeriesSubalgebra (R : Type*) [CommSemiring R] (n : ℕ) :
    (elemSymmQSym R n : MvPowerSeries ℕ+ R) ∈ symSeriesSubalgebra R := by
  refine mem_symSeriesSubalgebra_iff.mpr
    ⟨(elemSymmQSym R n).property.1, MvPowerSeries.isSymmetric_iff.mpr fun σ ↦ ?_⟩
  change MvPowerSeries.rename σ.toEmbedding _ = _; ext m
  let m₀ := Finsupp.domCongr σ.symm m
  have hm : Finsupp.embDomain σ.toEmbedding m₀ = m := by
    rw [embDomain_eq_domCongr]; exact (Finsupp.domCongr σ).apply_symm_apply m
  rw [← hm, MvPowerSeries.coeff_embDomain_rename, elemSymmQSym_def, coeff_qsymMonomial,
    coeff_qsymMonomial]
  refine if_congr ?_ rfl rfl
  rw [parikhComp_eq_replicate_one_iff, parikhComp_eq_replicate_one_iff,
    Finsupp.support_embDomain, card_map, embDomain_eq_domCongr]
  exact and_congr_right' ⟨fun h y ↦ by
      simpa [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using h (σ.symm y),
    fun h x ↦ by simpa [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using h (σ x)⟩

theorem qsymMonomial_one_two_notMem_symSeriesSubalgebra (R : Type*) [CommSemiring R]
    [Nontrivial R] : (qsymMonomial R [1, 2] : MvPowerSeries ℕ+ R) ∉ symSeriesSubalgebra R := by
  intro hmem; let f : Fin 2 ↪o ℕ+ := repOrderEmb 2
  let α₁ : List ℕ+ := [1, 2]; let α₂ : List ℕ+ := [2, 1]
  let m₁ : ℕ+ →₀ ℕ := ∑ k : Fin α₁.length, Finsupp.single (f k) α₁[k.val].val
  let σ : Equiv.Perm ℕ+ := Equiv.swap 1 2
  have hc := MvPowerSeries.coeff_embDomain_rename σ.toEmbedding
    (qsymMonomial R α₁ : MvPowerSeries ℕ+ R) m₁
  rw [show MvPowerSeries.rename σ.toEmbedding (qsymMonomial R α₁ : MvPowerSeries ℕ+ R) = _ from
    MvPowerSeries.isSymmetric_iff.mp (mem_symSeriesSubalgebra_iff.mp hmem).2 σ,
    coeff_qsymMonomial, coeff_qsymMonomial, parikhComp_sum_single] at hc
  have hm₂ : Finsupp.embDomain σ.toEmbedding m₁ =
      ∑ k : Fin α₂.length, Finsupp.single (f k) α₂[k.val].val := by
    have he₁ : m₁ = Finsupp.single 1 1 + Finsupp.single 2 2 :=
      Fin.sum_univ_two fun k : Fin 2 ↦ Finsupp.single (f k) α₁[k.val].val
    have he₂ : (∑ k : Fin α₂.length, Finsupp.single (f k) α₂[k.val].val) =
        Finsupp.single 1 2 + Finsupp.single 2 1 :=
      Fin.sum_univ_two fun k : Fin 2 ↦ Finsupp.single (f k) α₂[k.val].val
    ext x; rw [embDomain_eq_domCongr, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Equiv.symm_swap, he₁, he₂]
    by_cases hx1 : x = 1; · subst hx1; simp
    by_cases hx2 : x = 2; · subst hx2; simp
    simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Ne.symm hx1, Ne.symm hx2]
  rw [hm₂, parikhComp_sum_single] at hc; simp [α₁, α₂] at hc

/-! ### 3. Partial-Sum Sets, Reversal-Complement $\omega$, and the Fundamental Basis -/

/-- Partial-sum set $D(\alpha) \subseteq \{1, \dots, |\alpha| - 1\}$ of `α : List ℕ+`. -/
def compPartialSums (α : List ℕ+) : Finset ℕ :=
  (Ico 1 α.length).image fun i ↦ compWeight (α.take i)

theorem compPartialSums_def (α : List ℕ+) :
    compPartialSums α = (Ico 1 α.length).image fun i ↦ compWeight (α.take i) := by rfl

@[simp] theorem compPartialSums_nil : compPartialSums [] = ∅ := by simp [compPartialSums]

@[simp] theorem compPartialSums_singleton (a : ℕ+) : compPartialSums [a] = ∅ := by
  simp [compPartialSums]

private lemma compPartialSums_cons_of_ne_nil (a : ℕ+) {α : List ℕ+} (hα : α ≠ []) :
    compPartialSums (a :: α) = insert a.val ((compPartialSums α).image (a.val + ·)) := by
  have := List.length_pos_iff_ne_nil.mpr hα
  ext x; simp only [compPartialSums, mem_insert, mem_image, mem_Ico, List.length_cons]
  refine ⟨fun ⟨i, ⟨_, _⟩, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases i with
    | zero => omega
    | succ j =>
        rw [List.take_succ_cons, compWeight_cons] at hx
        exact if hj : j = 0 then Or.inl (by subst hj; simpa using hx.symm)
          else Or.inr ⟨compWeight (α.take j), ⟨j, ⟨by omega, by omega⟩, rfl⟩, hx⟩
  · rcases h with rfl | ⟨_, ⟨j, ⟨_, _⟩, rfl⟩, rfl⟩
    · exact ⟨1, ⟨le_refl 1, by omega⟩, by simp⟩
    · exact ⟨j + 1, ⟨by omega, by omega⟩, by simp [List.take_succ_cons, compWeight_cons]⟩

theorem compPartialSums_subset_Ico (α : List ℕ+) : compPartialSums α ⊆ Ico 1 (compWeight α) := by
  induction α with
  | nil => simp
  | cons a t ih =>
      by_cases ht : t = []
      · subst ht; simp
      · rw [compPartialSums_cons_of_ne_nil a ht]
        have : 0 < compWeight t := by
          rcases List.exists_cons_of_ne_nil ht with ⟨b, _, rfl⟩
          rw [compWeight_cons]; have := b.pos; omega
        intro x hx; simp only [mem_insert, mem_image] at hx; rw [mem_Ico, compWeight_cons]
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact ⟨a.pos, by omega⟩
        · have := mem_Ico.mp (ih hy); omega

theorem card_compPartialSums (α : List ℕ+) : (compPartialSums α).card = α.length - 1 := by
  induction α with
  | nil => simp
  | cons a t ih =>
      by_cases ht : t = []
      · subst ht; simp
      · rw [compPartialSums_cons_of_ne_nil a ht, card_insert_of_notMem,
          card_image_of_injective _ (add_right_injective a.val), ih]
        · have := List.length_pos_iff_ne_nil.mpr ht; simp; omega
        · simp only [mem_image, not_exists, not_and]; intro y hy _
          have := (mem_Ico.mp (compPartialSums_subset_Ico t hy)).1; omega

theorem eq_of_compWeight_eq_of_compPartialSums_eq {α β : List ℕ+}
    (hw : compWeight α = compWeight β) (hd : compPartialSums α = compPartialSums β) : α = β := by
  induction α generalizing β with
  | nil => exact (compWeight_eq_zero_iff.mp (hw.symm.trans compWeight_nil)).symm
  | cons a ta ih =>
      have hβne : β ≠ [] := fun h ↦ by
        rw [h, compWeight_nil, compWeight_cons] at hw; have := a.pos; omega
      rcases List.exists_cons_of_ne_nil hβne with ⟨b, tb, rfl⟩
      have hlen : ta.length = tb.length := by simpa [card_compPartialSums] using congrArg card hd
      by_cases hta : ta = []
      · subst hta; obtain rfl : tb = [] := List.length_eq_zero_iff.mp hlen.symm
        simpa using PNat.eq (by simpa using hw)
      · have htb : tb ≠ [] := fun h ↦ hta (List.length_eq_zero_iff.mp (hlen.trans (by simp [h])))
        have hmin (c : ℕ+) (u : List ℕ+) (hu : u ≠ []) : (compPartialSums (c :: u)).min'
            ⟨c.val, by rw [compPartialSums_cons_of_ne_nil c hu]; simp⟩ = c.val :=
          le_antisymm (min'_le _ _ (by rw [compPartialSums_cons_of_ne_nil c hu]; simp))
            (le_min' _ _ _ fun x hx ↦ by
              rw [compPartialSums_cons_of_ne_nil c hu, mem_insert, mem_image] at hx
              rcases hx with rfl | ⟨_, _, rfl⟩ <;> omega)
        obtain rfl : a = b := PNat.eq (by rw [← hmin a ta hta, ← hmin b tb htb]; simp [hd])
        congr 1; refine ih (by simpa [compWeight_cons] using hw) ?_
        rw [compPartialSums_cons_of_ne_nil a hta, compPartialSums_cons_of_ne_nil a htb] at hd
        have hna (u : List ℕ+) : a.val ∉ (compPartialSums u).image (a.val + ·) := fun h ↦ by
          rcases mem_image.mp h with ⟨y, hy, _⟩
          have := (mem_Ico.mp (compPartialSums_subset_Ico u hy)).1; omega
        have her := congrArg (·.erase a.val) hd
        rw [erase_insert (hna ta), erase_insert (hna tb)] at her
        ext y; exact ⟨fun hy ↦ by
          rcases mem_image.mp (her ▸ mem_image_of_mem _ hy) with ⟨z, hz, hzy⟩
          exact (Nat.add_left_cancel hzy) ▸ hz, fun hy ↦ by
          rcases mem_image.mp (her.symm ▸ mem_image_of_mem _ hy) with ⟨z, hz, hzy⟩
          exact (Nat.add_left_cancel hzy) ▸ hz⟩

private def buildComp : ℕ → ℕ → Finset ℕ → List ℕ+
  | 0, _, _ | _ + 1, 0, _ => []
  | k + 1, n + 1, D =>
      if hD : D.Nonempty then
        let m := D.min' hD
        m.toPNat' :: buildComp k (n + 1 - m) ((D.erase m).image (· - m))
      else [(n + 1).toPNat']

private lemma buildComp_spec : ∀ (k n : ℕ) {D : Finset ℕ}, n ≤ k → D ⊆ Ico 1 n →
    compWeight (buildComp k n D) = n ∧ compPartialSums (buildComp k n D) = D
  | 0, n, D, _, hD => by
      obtain rfl : n = 0 := by omega
      obtain rfl : D = ∅ := subset_empty.mp (by simpa using hD); simp [buildComp]
  | _ + 1, 0, D, _, hD => by
      obtain rfl : D = ∅ := subset_empty.mp (by simpa using hD); simp [buildComp]
  | k + 1, n + 1, D, hkn, hD => by
      rw [buildComp]; by_cases hne : D.Nonempty
      · simp only [hne, ↓reduceDIte]
        set m₀ := D.min' hne; have hmD : m₀ ∈ D := min'_mem D hne
        have hm1 : 1 ≤ m₀ := (mem_Ico.mp (hD hmD)).1
        have hmval : (m₀.toPNat' : ℕ) = m₀ := PNat.toPNat'_coe hm1
        let D₂ := (D.erase m₀).image (· - m₀)
        have hD₂ : D₂ ⊆ Ico 1 (n + 1 - m₀) := fun y hy ↦ by
          rcases mem_image.mp hy with ⟨x, hx, rfl⟩
          have := lt_of_le_of_ne (min'_le D x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm
          have := (mem_Ico.mp (hD (mem_of_mem_erase hx))).2; rw [mem_Ico]; omega
        obtain ⟨hw₂, hd₂⟩ := buildComp_spec k (n + 1 - m₀) (by omega) hD₂
        have hne₂ : buildComp k (n + 1 - m₀) D₂ ≠ [] := fun h ↦ by
          rw [h, compWeight_nil] at hw₂; have := (mem_Ico.mp (hD hmD)).2; omega
        refine ⟨by rw [compWeight_cons, hmval, hw₂]; have := (mem_Ico.mp (hD hmD)).2; omega, ?_⟩
        rw [compPartialSums_cons_of_ne_nil _ hne₂, hmval, hd₂]
        have himg : D₂.image (m₀ + ·) = D.erase m₀ := by
          ext x; simp only [D₂, mem_image, mem_erase]
          exact ⟨fun ⟨_, ⟨z, ⟨hzm, hzD⟩, rfl⟩, hzx⟩ ↦ by
              have := min'_le D z hzD; obtain rfl : x = z := by omega
              exact ⟨hzm, hzD⟩,
            fun ⟨hxm, hxD⟩ ↦ ⟨x - m₀, ⟨x, ⟨hxm, hxD⟩, rfl⟩, by have := min'_le D x hxD; omega⟩⟩
        rw [himg, insert_erase hmD]
      · simp only [hne, ↓reduceDIte]
        obtain rfl : D = ∅ := not_nonempty_iff_eq_empty.mp hne
        simp [PNat.toPNat'_coe (Nat.succ_pos n)]

/-- Canonical bijection `{α : List ℕ+ // compWeight α = n} ≃ {D // D ∈ (Ico 1 n).powerset}`. -/
def compsOfWeightEquivPowerset (n : ℕ) :
    {α : List ℕ+ // compWeight α = n} ≃ {D : Finset ℕ // D ∈ (Ico 1 n).powerset} where
  toFun α := ⟨compPartialSums α.val, mem_powerset.mpr
    ((compPartialSums_subset_Ico α.val).trans (by rw [α.property]))⟩
  invFun D := ⟨buildComp n n D.val, (buildComp_spec n n le_rfl (mem_powerset.mp D.property)).1⟩
  left_inv α := Subtype.ext <| by
    obtain ⟨hw, hd⟩ := buildComp_spec n n le_rfl
      ((compPartialSums_subset_Ico α.val).trans (by rw [α.property]))
    exact eq_of_compWeight_eq_of_compPartialSums_eq (hw.trans α.property.symm) hd
  right_inv D := Subtype.ext (buildComp_spec n n le_rfl (mem_powerset.mp D.property)).2

@[simp] theorem compsOfWeightEquivPowerset_apply_coe (n : ℕ)
    (α : {α : List ℕ+ // compWeight α = n}) :
    ((compsOfWeightEquivPowerset n α) : Finset ℕ) = compPartialSums α.val := by rfl

theorem compPartialSums_nearConcat (α β : List ℕ+) :
    compPartialSums (nearConcat α β) =
      compPartialSums α ∪ (compPartialSums β).image (compWeight α + ·) := by
  induction α with
  | nil => simp
  | cons a ta ih =>
      cases ta with
      | nil =>
          cases β with
          | nil => simp
          | cons b tb =>
              rw [nearConcat_singleton_cons]; by_cases htb : tb = []
              · subst htb; simp
              · rw [compPartialSums_cons_of_ne_nil (a + b) htb,
                  compPartialSums_cons_of_ne_nil b htb]
                ext x; simp [mem_insert, mem_image, add_assoc]
      | cons a' u =>
          have hcons : nearConcat (a :: a' :: u) β = a :: nearConcat (a' :: u) β := rfl
          have hne : nearConcat (a' :: u) β ≠ [] := by
            cases β with
            | nil => rw [nearConcat_nil_right]; exact List.cons_ne_nil _ _
            | cons b tb =>
                have hl := length_nearConcat (List.cons_ne_nil a' u) (List.cons_ne_nil b tb)
                intro h; simp [h] at hl; omega
          rw [hcons, compPartialSums_cons_of_ne_nil a hne,
            compPartialSums_cons_of_ne_nil a (List.cons_ne_nil _ _), ih]
          ext x; simp only [mem_insert, mem_union, mem_image, compWeight_cons]; grind

theorem compPartialSums_append {α β : List ℕ+} (hα : α ≠ []) (hβ : β ≠ []) :
    compPartialSums (α ++ β) =
      compPartialSums α ∪ insert (compWeight α) ((compPartialSums β).image (compWeight α + ·)) := by
  induction α with
  | nil => exact absurd rfl hα
  | cons a ta ih =>
      by_cases hta : ta = []
      · subst hta; simp [compPartialSums_cons_of_ne_nil a hβ]
      · rw [List.cons_append, compPartialSums_cons_of_ne_nil a (by simp [hβ]),
          compPartialSums_cons_of_ne_nil a hta, ih hta]
        ext x; simp only [mem_insert, mem_union, mem_image, compWeight_cons]; grind

private lemma coeffH_RBasis_int_ne_zero (γ α : List ℕ+) :
    coeffH α (RBasis γ : NSym ℤ) ≠ 0 ↔ Coarsens γ α := by
  rw [RBasis_eq_sum_coarsenings, map_sum]
  simp_rw [map_smul, coeffH_HBasis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : Coarsens γ α
  · rw [sum_eq_single α (fun _ _ hne ↦ ite_eq_right_iff.mpr fun e ↦ absurd e hne)
      (fun hn ↦ absurd (mem_coarsenings_iff.mpr h) hn)]
    simp [h, pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)]
  · simp only [h, iff_false, not_not]; exact sum_eq_zero fun β hβ ↦
      ite_eq_right_iff.mpr fun e ↦ absurd (e ▸ mem_coarsenings_iff.mp hβ) h

private lemma coeffH_HBasis_singleton_mul_RBasis (a : ℕ+) (t α : List ℕ+) :
    coeffH α ((HBasis [a] : NSym ℤ) * RBasis t) =
      match α with | [] => 0 | c :: β => if c = a then coeffH β (RBasis t : NSym ℤ) else 0 := by
  rw [RBasis_eq_sum_coarsenings, Finset.mul_sum, map_sum]
  simp_rw [Algebra.mul_smul_comm, HBasis_mul, List.singleton_append, map_smul, coeffH_HBasis,
    smul_eq_mul]
  cases α with
  | nil => simp
  | cons c β =>
      by_cases hca : c = a
      · subst hca; simp only [↓reduceIte]; rw [map_sum]
        simp_rw [map_smul, coeffH_HBasis, smul_eq_mul]; exact sum_congr rfl fun _ _ ↦ by simp
      · simp only [hca, ↓reduceIte]; exact sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
          (ite_eq_right_iff.mpr fun e ↦ absurd (List.cons.inj e).1.symm hca)

private lemma coarsens_imp_subset {γ α : List ℕ+} :
    Coarsens γ α → compWeight γ = compWeight α ∧ compPartialSums α ⊆ compPartialSums γ := by
  generalize hn : γ.length = n
  induction n using Nat.strong_induction_on generalizing γ α with
  | ind n ih =>
      intro h; have hw : compWeight γ = compWeight α := by
        rcases h with ⟨S, rfl⟩; exact (compWeight_coarsenComp γ S).symm
      refine ⟨hw, ?_⟩; cases γ with
      | nil => simp [compWeight_eq_zero_iff.mp hw.symm]
      | cons a rest =>
          cases rest with
          | nil =>
              have hnz := (coeffH_RBasis_int_ne_zero [a] α).mpr h
              rw [RBasis_singleton, coeffH_HBasis] at hnz
              by_cases e : [a] = α <;> simp_all
          | cons b u =>
              set t := b :: u; set m := (a + b) :: u
              have hmul := congrArg (coeffH (R := ℤ) α)
                (RBasis_mul (R := ℤ) (List.cons_ne_nil a []) (List.cons_ne_nil b u))
              rw [RBasis_singleton, show [a] ++ t = a :: t from rfl, nearConcat_singleton_cons,
                map_add] at hmul
              have hnz := (coeffH_RBasis_int_ne_zero (a :: t) α).mpr h
              have hDm : compPartialSums m = (compPartialSums t).image (a.val + ·) := by
                change compPartialSums (nearConcat [a] t) = _; simp [compPartialSums_nearConcat]
              have hDat : compPartialSums (a :: t) = insert a.val (compPartialSums m) := by
                rw [compPartialSums_cons_of_ne_nil a (List.cons_ne_nil b u), hDm]
              by_cases hm0 : coeffH α (RBasis m : NSym ℤ) ≠ 0
              · exact ((ih m.length (by simp [← hn, m, t]) rfl
                  ((coeffH_RBasis_int_ne_zero m α).mp hm0)).2).trans (hDat ▸ subset_insert _ _)
              · push Not at hm0; rw [hm0, add_zero] at hmul
                have ht0 : coeffH α ((HBasis [a] : NSym ℤ) * RBasis t) ≠ 0 := hmul ▸ hnz
                rw [coeffH_HBasis_singleton_mul_RBasis] at ht0
                cases α with
                | nil => exact absurd rfl ht0
                | cons c β =>
                    by_cases hca : c = a
                    · subst hca; simp only [↓reduceIte] at ht0
                      obtain ⟨hwβ, hsβ⟩ := ih t.length (by simp [← hn, t]) rfl
                        ((coeffH_RBasis_int_ne_zero t β).mp ht0)
                      have hβne : β ≠ [] := fun e ↦ by simp [e, t, compWeight_cons] at hwβ
                      rw [compPartialSums_cons_of_ne_nil c hβne, hDat, hDm]
                      exact insert_subset_insert _ (image_subset_image hsβ)
                    · simp [hca] at ht0

/-- `Coarsens γ α` holds iff `compWeight γ = compWeight α` and
`compPartialSums α ⊆ compPartialSums γ`. -/
theorem compPartialSums_coarsens_iff {γ α : List ℕ+} :
    Coarsens γ α ↔ compWeight γ = compWeight α ∧ compPartialSums α ⊆ compPartialSums γ := by
  let B := (compsOfWeight (compWeight γ)).filter (fun β ↦ compPartialSums β ⊆ compPartialSums γ)
  have hAB : coarsenings γ ⊆ B := fun β hβ ↦ by
    obtain ⟨hw, hs⟩ := coarsens_imp_subset (mem_coarsenings_iff.mp hβ)
    exact mem_filter.mpr ⟨mem_compsOfWeight_iff.mpr hw.symm, hs⟩
  have hBimg : B ⊆ (compPartialSums γ).powerset.image
      (buildComp (compWeight γ) (compWeight γ)) := fun β hβ ↦ by
    obtain ⟨hw, hs⟩ := mem_filter.mp hβ; rw [mem_compsOfWeight_iff] at hw
    obtain ⟨hw', hd'⟩ := buildComp_spec (compWeight γ) (compWeight γ) le_rfl
      (hs.trans (compPartialSums_subset_Ico γ))
    exact mem_image.mpr ⟨compPartialSums β, mem_powerset.mpr hs,
      eq_of_compWeight_eq_of_compPartialSums_eq (hw'.trans hw.symm) hd'⟩
  have hcardA : 2 ^ (γ.length - 1) ≤ (coarsenings γ).card := by
    have hsub : univ.image (coarsenComp γ) ⊆ coarsenings γ :=
      image_subset_iff.mpr fun S _ ↦ mem_coarsenings_iff.mpr ⟨S, rfl⟩
    simpa [card_image_of_injective _ (coarsenComp_injective γ)] using card_le_card hsub
  have hcardB : B.card ≤ 2 ^ (γ.length - 1) :=
    (card_le_card hBimg).trans <| card_image_le.trans <| by simp [card_compPartialSums]
  have heq := eq_of_subset_of_card_le hAB (hcardB.trans hcardA)
  simpa [B, ← mem_coarsenings_iff, mem_compsOfWeight_iff, eq_comm] using congrArg (α ∈ ·) heq

private lemma compPartialSums_reverse (α : List ℕ+) :
    compPartialSums α.reverse = (compPartialSums α).image (compWeight α - ·) := by
  induction α with
  | nil => simp
  | cons a t ih =>
      by_cases ht : t = []
      · subst ht; simp
      · rw [List.reverse_cons, compPartialSums_append (by simpa using ht) (List.cons_ne_nil a []),
          compPartialSums_cons_of_ne_nil a ht, ih]
        simp only [compPartialSums_singleton, image_empty, insert_empty_eq, union_singleton,
          compWeight_reverse, compWeight_cons]
        ext x; simp only [mem_insert, mem_image]
        exact ⟨fun h ↦ by
            rcases h with rfl | ⟨y, hy, rfl⟩
            · exact ⟨a.val, Or.inl rfl, by omega⟩
            · have := (mem_Ico.mp (compPartialSums_subset_Ico t hy)).2
              exact ⟨a.val + y, Or.inr ⟨y, hy, rfl⟩, by omega⟩,
          fun ⟨z, hz, hxz⟩ ↦ by
            rcases hz with rfl | ⟨y, hy, rfl⟩
            · exact Or.inl (by omega)
            · have := (mem_Ico.mp (compPartialSums_subset_Ico t hy)).2
              exact Or.inr ⟨y, hy, by omega⟩⟩

/-- Reversal-complement involution $\omega(\alpha)$ on strong compositions. -/
def compOmega (α : List ℕ+) : List ℕ+ :=
  buildComp (compWeight α) (compWeight α) (Ico 1 (compWeight α) \ compPartialSums α.reverse)

@[simp] theorem compWeight_compOmega (α : List ℕ+) : compWeight (compOmega α) = compWeight α :=
  (buildComp_spec (compWeight α) (compWeight α) le_rfl sdiff_subset).1

@[simp] theorem compPartialSums_compOmega (α : List ℕ+) :
    compPartialSums (compOmega α) = Ico 1 (compWeight α) \ compPartialSums α.reverse :=
  (buildComp_spec (compWeight α) (compWeight α) le_rfl sdiff_subset).2

@[simp] theorem compOmega_nil : compOmega [] = [] :=
  eq_of_compWeight_eq_of_compPartialSums_eq (by simp) (by simp)

private lemma compWeight_replicate_one : ∀ n : ℕ, compWeight (List.replicate n 1) = n
  | 0 => by simp
  | n + 1 => by rw [List.replicate_succ, compWeight_cons, compWeight_replicate_one n]; dsimp; omega

private lemma compPartialSums_replicate_one : ∀ n : ℕ,
    compPartialSums (List.replicate n 1) = Ico 1 n
  | 0 | 1 => by simp
  | n + 2 => by
      rw [List.replicate_succ, compPartialSums_cons_of_ne_nil 1 (by simp),
        compPartialSums_replicate_one (n + 1)]
      ext x; simp only [mem_insert, mem_image, mem_Ico, PNat.val_ofNat]
      exact ⟨fun h ↦ by rcases h with rfl | ⟨_, ⟨_, _⟩, rfl⟩ <;> omega, fun ⟨_, _⟩ ↦
        if hx : x = 1 then Or.inl hx else Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩⟩

@[simp] theorem compOmega_singleton (a : ℕ+) : compOmega [a] = List.replicate a.val 1 :=
  eq_of_compWeight_eq_of_compPartialSums_eq (by simp [compWeight_replicate_one])
    (by simp [compPartialSums_replicate_one])

@[simp] theorem compOmega_compOmega (α : List ℕ+) : compOmega (compOmega α) = α := by
  apply eq_of_compWeight_eq_of_compPartialSums_eq (by simp)
  rw [compPartialSums_compOmega, compPartialSums_reverse, compWeight_compOmega,
    compPartialSums_compOmega, compPartialSums_reverse]
  ext x; simp only [mem_sdiff, mem_Ico, mem_image]
  refine ⟨fun ⟨⟨hx1, hx2⟩, hnot⟩ ↦ ?_, fun hxα ↦ ⟨mem_Ico.mp (compPartialSums_subset_Ico α hxα),
    fun ⟨_, ⟨_, hznot⟩, hzx⟩ ↦ hznot ⟨x, hxα, by omega⟩⟩⟩
  by_contra hxα; refine hnot ⟨compWeight α - x, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
  rintro ⟨y, hy, _⟩; have := mem_Ico.mp (compPartialSums_subset_Ico α hy)
  exact hxα ((show y = x by omega) ▸ hy)

theorem compOmega_append (α β : List ℕ+) :
    compOmega (α ++ β) = nearConcat (compOmega β) (compOmega α) := by
  by_cases hα : α = []; · subst hα; simp
  by_cases hβ : β = []; · subst hβ; simp
  apply eq_of_compWeight_eq_of_compPartialSums_eq (by simp [add_comm])
  rw [compPartialSums_compOmega, List.reverse_append,
    compPartialSums_append (by simpa using hβ) (by simpa using hα), compPartialSums_nearConcat,
    compPartialSums_compOmega, compPartialSums_compOmega]
  simp only [compWeight_append, compWeight_reverse, compWeight_compOmega]
  ext x; simp only [mem_sdiff, mem_Ico, mem_union, mem_insert, mem_image]
  refine ⟨fun ⟨⟨hx1, hx2⟩, hnot⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy x (compWeight β) with hlt | rfl | hgt
    · exact Or.inl ⟨⟨hx1, hlt⟩, fun h ↦ hnot (Or.inl h)⟩
    · exact absurd (Or.inr (Or.inl rfl)) hnot
    · exact Or.inr ⟨x - compWeight β, ⟨⟨by omega, by omega⟩,
        fun h ↦ hnot (Or.inr (Or.inr ⟨x - compWeight β, h, by omega⟩))⟩, by omega⟩
  · rintro (⟨⟨hx1, hx2⟩, hnot⟩ | ⟨y, ⟨⟨hy1, hy2⟩, hnot⟩, rfl⟩)
    · refine ⟨⟨hx1, by omega⟩, ?_⟩; rintro (h | rfl | ⟨_, _, _⟩) <;> [exact hnot h; omega; omega]
    · refine ⟨⟨by omega, by omega⟩, ?_⟩; rintro (h | h | ⟨z, hz, hzy⟩)
      · have hrev := (mem_Ico.mp (compPartialSums_subset_Ico β.reverse h)).2
        rw [compWeight_reverse] at hrev; omega
      · omega
      · exact hnot ((Nat.add_left_cancel hzy) ▸ hz)

theorem compOmega_nearConcat (α β : List ℕ+) :
    compOmega (nearConcat α β) = compOmega β ++ compOmega α := by
  have h := compOmega_append (compOmega β) (compOmega α)
  rw [compOmega_compOmega, compOmega_compOmega] at h; rw [← h, compOmega_compOmega]

/-- Gessel's fundamental quasisymmetric power series $F_\alpha \in \mathrm{QSymSeries}(R)$. -/
noncomputable def fundamentalQSymSeries (R : Type*) [CommSemiring R] (α : List ℕ+) :
    QSymSeries R := by
  classical exact ∑ γ ∈ (compsOfWeight (compWeight α)).filter (Coarsens · α), qsymMonomial R γ

theorem fundamentalQSymSeries_def (R : Type*) [CommSemiring R] (α : List ℕ+)
    [DecidablePred (Coarsens · α)] : fundamentalQSymSeries R α =
      ∑ γ ∈ (compsOfWeight (compWeight α)).filter (Coarsens · α), qsymMonomial R γ := by
  rw [fundamentalQSymSeries]; congr 1; ext γ; simp

@[simp, grind =] theorem coeff_fundamentalQSymSeries (R : Type*) [CommSemiring R] (α : List ℕ+)
    (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff (R := R) m (fundamentalQSymSeries R α : MvPowerSeries ℕ+ R) =
      if m.degree = compWeight α ∧ compPartialSums α ⊆ compPartialSums (parikhComp m)
        then 1 else 0 := by
  classical
  rw [fundamentalQSymSeries_def, AddSubmonoidClass.coe_finsetSum, map_sum]
  simp_rw [coeff_qsymMonomial]
  have hmem : parikhComp m ∈ (compsOfWeight (compWeight α)).filter (Coarsens · α) ↔
      m.degree = compWeight α ∧ compPartialSums α ⊆ compPartialSums (parikhComp m) := by
    rw [mem_filter, mem_compsOfWeight_iff, compPartialSums_coarsens_iff, compWeight_parikhComp]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1, h2⟩⟩
  by_cases h : m.degree = compWeight α ∧ compPartialSums α ⊆ compPartialSums (parikhComp m)
  · rw [sum_eq_single (parikhComp m)
      (fun _ _ hne ↦ ite_eq_right_iff.mpr fun e ↦ absurd e hne.symm)
      (fun hnot ↦ absurd (hmem.mpr h) hnot)]; simp [h]
  · simp only [h, ↓reduceIte]
    exact sum_eq_zero fun γ hγ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hmem.mp (heq.symm ▸ hγ)) h

@[simp] theorem fundamentalQSymSeries_nil (R : Type*) [CommSemiring R] :
    fundamentalQSymSeries R [] = 1 := by
  ext m; simp [MvPowerSeries.coeff_one, Finsupp.degree_eq_zero_iff]

theorem fundamentalQSymSeries_singleton (R : Type*) [CommSemiring R] (m : ℕ+) :
    fundamentalQSymSeries R [m] = completeHomogQSym R m.val := by ext d; simp

theorem fundamentalQSymSeries_replicate_one (R : Type*) [CommSemiring R] (n : ℕ) :
    fundamentalQSymSeries R (List.replicate n 1) = elemSymmQSym R n := by
  ext m; rw [coeff_fundamentalQSymSeries, elemSymmQSym_def, coeff_qsymMonomial,
    compWeight_replicate_one, compPartialSums_replicate_one]
  refine if_congr ⟨fun ⟨hd, hsub⟩ ↦ eq_of_compWeight_eq_of_compPartialSums_eq
    (by rw [compWeight_parikhComp, hd, compWeight_replicate_one]) ?_,
    fun h ↦ ⟨by rw [← compWeight_parikhComp, h, compWeight_replicate_one],
      by rw [h, compPartialSums_replicate_one]⟩⟩ rfl rfl
  rw [compPartialSums_replicate_one]
  exact Subset.antisymm (by have := compPartialSums_subset_Ico (parikhComp m); rwa [
    compWeight_parikhComp, hd] at this) hsub

private lemma mem_compPartialSums_parikhComp_iff_lt {n : ℕ} {f : Fin n → ℕ+} (hf : Monotone f)
    {m : ℕ+ →₀ ℕ} (hm : ∑ k : Fin n, Finsupp.single (f k) 1 = m) {j : ℕ} (hj : j + 1 < n) :
    j + 1 ∈ compPartialSums (parikhComp m) ↔ f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩ := by
  let S : ℕ+ → Finset (Fin n) := fun y ↦ univ.filter (fun k : Fin n ↦ f k ≤ y)
  have hclt (r : ℕ) (hr : r ≤ n) : (univ.filter (fun k : Fin n ↦ k.val < r)).card = r := by
    rw [← card_image_of_injective _ Fin.val_injective, show
      (univ.filter (fun k : Fin n ↦ k.val < r)).image Fin.val = range r by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hr⟩, hx, rfl⟩⟩,
      card_range]
  have hScard_iff (y : ℕ+) : (S y).card = j + 1 ↔ f ⟨j, by omega⟩ ≤ y ∧ y < f ⟨j + 1, hj⟩ := by
    refine ⟨fun hc ↦ ⟨not_lt.mp fun hyj ↦ ?_, not_le.mp fun hjy ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hs : S y ⊆ univ.filter (fun k : Fin n ↦ k.val < j) := fun k hk ↦ mem_filter.mpr
        ⟨mem_univ k, by
          by_contra hge; have hle : (⟨j, by omega⟩ : Fin n) ≤ k := by change j ≤ k.val; omega
          exact not_le_of_gt hyj ((hf hle).trans (mem_filter.mp hk).2)⟩
      have := hclt j (by omega) ▸ card_le_card hs; omega
    · have hs : univ.filter (fun k : Fin n ↦ k.val < j + 2) ⊆ S y := fun k hk ↦ mem_filter.mpr
        ⟨mem_univ k, (hf (show k ≤ ⟨j + 1, hj⟩ by
          change k.val ≤ j + 1; have := (mem_filter.mp hk).2; omega)).trans hjy⟩
      have := hclt (j + 2) hj ▸ card_le_card hs; omega
    · rw [show S y = univ.filter (fun k : Fin n ↦ k.val < j + 1) by
        ext k; simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨fun hky ↦ by
            by_contra hge; have hle : (⟨j + 1, hj⟩ : Fin n) ≤ k := by change j + 1 ≤ k.val; omega
            exact not_lt_of_ge ((hf hle).trans hky) h2,
          fun hkj ↦ (hf (show k ≤ ⟨j, by omega⟩ by change k.val ≤ j; omega)).trans h1⟩,
        hclt (j + 1) hj.le]
  have hfk (k : Fin n) : f k ∈ m.support := by
    rw [← hm, Finsupp.mem_support_iff, sum_apply]
    intro hz; have := (sum_eq_zero_iff.mp hz) k (mem_univ k); simp at this
  have hS_sum (y : ℕ+) : (S y).card = ∑ z ∈ m.support.filter (· ≤ y), m z := by
    have h1 : ∑ z ∈ m.support.filter (· ≤ y), m z =
        ∑ k : Fin n, ∑ z ∈ m.support.filter (· ≤ y), Finsupp.single (f k) 1 z := by
      conv_lhs => enter [2, z]; rw [← hm, sum_apply]
      exact sum_comm
    have h2 (k : Fin n) : (∑ z ∈ m.support.filter (· ≤ y), Finsupp.single (f k) 1 z) =
        if f k ≤ y then 1 else 0 := by
      by_cases hky : f k ≤ y
      · rw [sum_eq_single (f k) (fun _ _ hz ↦ Finsupp.single_eq_of_ne hz)
          (fun h ↦ absurd (mem_filter.mpr ⟨hfk k, hky⟩) h)]; simp [hky]
      · simp only [hky, ↓reduceIte]; exact sum_eq_zero fun z hz ↦
          Finsupp.single_eq_of_ne fun h ↦ hky (h ▸ (mem_filter.mp hz).2)
    rw [h1]; simp_rw [h2]; simp [S, sum_boole]
  let g := m.support.orderEmbOfFin rfl
  have htake (i : ℕ) (_ : 1 ≤ i) (_ : i < m.support.card) :
      compWeight ((parikhComp m).take i) = (S (g ⟨i - 1, by omega⟩)).card := by
    rw [hS_sum, compWeight_def, List.map_take, parikhComp_def, ← List.map_take]
    have hsort : (m.support.sort (· ≤ ·)).take i =
        (List.finRange i).map fun r : Fin i ↦ g ⟨r.val, by omega⟩ :=
      List.ext_getElem (by simp; omega) fun r _ _ ↦ by simp [g, Finset.orderEmbOfFin_apply]
    have hflt : m.support.filter (· ≤ g ⟨i - 1, by omega⟩) =
        univ.image fun r : Fin i ↦ g ⟨r.val, by omega⟩ := by
      ext z; simp only [mem_filter, mem_image, mem_univ, true_and]
      refine ⟨fun ⟨hz, hle⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸
        ⟨m.support.orderEmbOfFin_mem rfl _, g.monotone (by change r.val ≤ i - 1; omega)⟩⟩
      obtain ⟨q, rfl⟩ : ∃ q : Fin m.support.card, g q = z := (by simp [g, hz] : z ∈ Set.range g)
      have hqi : q.val ≤ i - 1 := by
        simpa using Fin.le_def.mp (g.le_iff_le.mp hle : q ≤ (⟨i - 1, by omega⟩ : _))
      exact ⟨⟨q.val, by omega⟩, rfl⟩
    rw [hsort, List.map_map, hflt, sum_image fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj (g.injective h)),
      ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
  refine ⟨fun hjD ↦ ?_, fun hlt ↦ ?_⟩
  · rcases mem_image.mp hjD with ⟨i, hiIco, hij⟩
    rw [mem_Ico, length_parikhComp] at hiIco
    have := (hScard_iff (g ⟨i - 1, by omega⟩)).mp ((htake i hiIco.1 hiIco.2).symm.trans hij)
    exact lt_of_le_of_lt this.1 this.2
  · obtain ⟨q, hq⟩ : ∃ q : Fin m.support.card, g q = f ⟨j, by omega⟩ :=
      (by simp [g, hfk ⟨j, by omega⟩] : f ⟨j, by omega⟩ ∈ Set.range g)
    obtain ⟨q', hq'⟩ : ∃ q' : Fin m.support.card, g q' = f ⟨j + 1, hj⟩ :=
      (by simp [g, hfk ⟨j + 1, hj⟩] : f ⟨j + 1, hj⟩ ∈ Set.range g)
    have hqq' : q < q' := g.lt_iff_lt.mp (by rw [hq, hq']; exact hlt)
    rw [compPartialSums_def, mem_image]
    refine ⟨q.val + 1, mem_Ico.mpr ⟨by omega, by rw [length_parikhComp]; omega⟩, ?_⟩
    rw [htake (q.val + 1) (by omega) (by omega)]
    simpa [hq] using (hScard_iff (f ⟨j, by omega⟩)).mpr ⟨le_rfl, hlt⟩

theorem hasSum_fundamentalQSymSeries (R : Type*) [CommSemiring R] [TopologicalSpace R]
    (α : List ℕ+) :
    HasSum (fun f : {f : Fin (compWeight α) → ℕ+ // Monotone f ∧
        ∀ (j : ℕ) (hj : j + 1 < compWeight α),
          j + 1 ∈ compPartialSums α → f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩} ↦
        ∏ k : Fin (compWeight α), (MvPowerSeries.X (f.val k) : MvPowerSeries ℕ+ R))
      (fundamentalQSymSeries R α : MvPowerSeries ℕ+ R) := by
  have hprod (f : Fin (compWeight α) → ℕ+) :
      (∏ k : Fin (compWeight α), (MvPowerSeries.X (f k) : MvPowerSeries ℕ+ R)) =
        MvPowerSeries.monomial (∑ k : Fin (compWeight α), Finsupp.single (f k) 1) 1 := by
    simpa using prod_X_pow_eq_monomial (R := R) univ f (fun _ ↦ 1)
  simp_rw [hprod]
  refine hasSum_of_unique_monomial _ _
    (fun m ↦ m.degree = compWeight α ∧ compPartialSums α ⊆ compPartialSums (parikhComp m))
    (coeff_fundamentalQSymSeries R α) (fun _ ⟨hd, hsub⟩ ↦ ?_) fun x ↦ ⟨?_, fun r hr ↦ ?_⟩
  · obtain ⟨⟨f₀, hm₀⟩, hf₀, hu⟩ := existsUnique_monotone_tuple_of_deg hd
    exact ⟨⟨f₀, hm₀, fun j hj hjα ↦
      (mem_compPartialSums_parikhComp_iff_lt hm₀ hf₀ hj).mp (hsub hjα)⟩, hf₀, fun x hx ↦
      Subtype.ext (congrArg (Subtype.val : {f : Fin (compWeight α) → ℕ+ // Monotone f} → _)
        (hu ⟨x.val, x.property.1⟩ hx))⟩
  · rw [map_sum]; simp_rw [Finsupp.degree_single]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · have hrIco := mem_Ico.mp (compPartialSums_subset_Ico α hr)
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    exact (mem_compPartialSums_parikhComp_iff_lt x.property.1 rfl hrIco.2).mpr
        (x.property.2 j hrIco.2 hr)

private lemma sum_coarsenings_lower {R : Type*} [CommRing R] (δ α : List ℕ+)
    [DecidablePred (Coarsens · α)] :
    (∑ γ ∈ (coarsenings δ).filter (Coarsens · α), (-1 : R) ^ (γ.length - α.length)) =
      if δ = α then 1 else 0 := by
  have h := congrArg (coeffH (R := R) α) (HBasis_eq_sum_coarsenings_RBasis (R := R) δ)
  rw [coeffH_HBasis, map_sum] at h; rw [h, sum_filter]; refine sum_congr rfl fun γ _ ↦ ?_
  rw [RBasis_eq_sum_coarsenings, map_sum]
  simp_rw [map_smul, coeffH_HBasis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hc : Coarsens γ α
  · rw [sum_eq_single α (fun _ _ hne ↦ ite_eq_right_iff.mpr fun e ↦ absurd e hne)
      (fun hn ↦ absurd (mem_coarsenings_iff.mpr hc) hn)]; simp [hc]
  · simp only [hc, ↓reduceIte]; symm; exact sum_eq_zero fun β hβ ↦
      ite_eq_right_iff.mpr fun e ↦ absurd (e ▸ mem_coarsenings_iff.mp hβ) hc

private lemma sum_coarsenings_upper {R : Type*} [CommRing R] (δ α : List ℕ+)
    [DecidablePred (Coarsens · α)] :
    (∑ γ ∈ (coarsenings δ).filter (Coarsens · α), (-1 : R) ^ (δ.length - γ.length)) =
      if δ = α then 1 else 0 := by
  have h := congrArg (fun x ↦ (basisR R).repr x α) (RBasis_eq_sum_coarsenings (R := R) δ)
  rw [← basisR_apply, Module.Basis.repr_self, Finsupp.single_apply, map_sum, sum_apply] at h
  rw [show (if δ = α then (1 : R) else 0) = if α = δ then 1 else 0 from
      if_congr eq_comm rfl rfl, h, sum_filter]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [map_smul, smul_apply, HBasis_eq_sum_coarsenings_RBasis, map_sum,
    sum_apply, smul_eq_mul]
  simp_rw [← basisR_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hc : Coarsens γ α
  · rw [sum_eq_single α (fun _ _ hne ↦ ite_eq_right_iff.mpr fun e ↦ absurd e.symm hne)
      (fun hn ↦ absurd (mem_coarsenings_iff.mpr hc) hn)]; simp [hc]
  · simp only [hc, ↓reduceIte]; symm; refine mul_eq_zero_of_right _ (sum_eq_zero fun β hβ ↦ ?_)
    exact ite_eq_right_iff.mpr fun e ↦ absurd (e.symm ▸ mem_coarsenings_iff.mp hβ) hc

private lemma sum_refinements_smul {R : Type*} [CommRing R] [DecidableRel Coarsens] (α : List ℕ+)
    (c : List ℕ+ → List ℕ+ → R)
    (hc : ∀ δ, ∑ γ ∈ (coarsenings δ).filter (Coarsens · α), c δ γ =
      if δ = α then 1 else 0) :
    (∑ γ ∈ (compsOfWeight (compWeight α)).filter (fun γ ↦ Coarsens γ α),
      ∑ δ ∈ (compsOfWeight (compWeight γ)).filter (fun δ ↦ Coarsens δ γ),
        c δ γ • qsymMonomial R δ) = qsymMonomial R α := by
  set n := compWeight α
  have hexp : ∀ γ ∈ (compsOfWeight n).filter (fun γ ↦ Coarsens γ α),
      (∑ δ ∈ (compsOfWeight (compWeight γ)).filter (fun δ ↦ Coarsens δ γ),
          c δ γ • qsymMonomial R δ) =
        ∑ δ ∈ (compsOfWeight n).filter (fun δ ↦ Coarsens δ α),
          (if Coarsens δ γ then c δ γ else 0) • qsymMonomial R δ := fun γ hγ ↦ by
    rw [mem_compsOfWeight_iff.mp (mem_filter.mp hγ).1]; simp_rw [ite_smul, zero_smul, ← sum_filter]
    exact sum_congr (by ext δ; simp only [mem_filter]; exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨⟨h1, coarsens_trans h2 (mem_filter.mp hγ).2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩)
      fun _ _ ↦ rfl
  rw [sum_congr rfl hexp, sum_comm, sum_eq_single α]
  · rw [← sum_smul]; simp_rw [← sum_filter]
    have hflt : ((compsOfWeight n).filter (fun γ ↦ Coarsens γ α)).filter (fun γ ↦ Coarsens α γ) =
        (coarsenings α).filter (fun γ ↦ Coarsens γ α) := by
      ext γ; simp only [mem_filter, mem_compsOfWeight_iff, mem_coarsenings_iff]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩,
        fun ⟨h2, h1⟩ ↦ ⟨⟨(compPartialSums_coarsens_iff.mp h1).1, h1⟩, h2⟩⟩
    rw [hflt, hc α]; simp
  · intro δ _ hne; rw [← sum_smul]; simp_rw [← sum_filter]
    have hflt : ((compsOfWeight n).filter (fun γ ↦ Coarsens γ α)).filter (fun γ ↦ Coarsens δ γ) =
        (coarsenings δ).filter (fun γ ↦ Coarsens γ α) := by
      ext γ; simp only [mem_filter, mem_compsOfWeight_iff, mem_coarsenings_iff]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩,
        fun ⟨h2, h1⟩ ↦ ⟨⟨(compPartialSums_coarsens_iff.mp h1).1, h1⟩, h2⟩⟩
    rw [hflt, hc δ]; simp [hne]
  · exact fun h ↦ absurd ((mem_filter (p := fun δ ↦ Coarsens δ α)).mpr
      ⟨mem_compsOfWeight_iff.mpr rfl, coarsens_refl α⟩) h

theorem qsymMonomial_eq_sum_fundamentalQSymSeries (R : Type*) [CommRing R] (α : List ℕ+)
    [inst : DecidablePred (Coarsens · α)] :
    qsymMonomial R α =
      ∑ γ ∈ (compsOfWeight (compWeight α)).filter (Coarsens · α),
        ((-1 : R) ^ (γ.length - α.length)) • fundamentalQSymSeries R γ := by
  classical
  have hconv : (compsOfWeight (compWeight α)).filter (Coarsens · α) =
      @Finset.filter _ (Coarsens · α) (Classical.decPred _) (compsOfWeight (compWeight α)) := by
    ext γ; simp
  rw [hconv]; clear hconv inst
  simp_rw [fundamentalQSymSeries_def, smul_sum]
  exact (sum_refinements_smul α (fun _ γ ↦ (-1 : R) ^ (γ.length - α.length))
    fun δ ↦ sum_coarsenings_lower δ α).symm

/-- Gessel's fundamental `R`-module basis $\{F_\alpha\}$ of `QSymSeries R`. -/
noncomputable def basisQSymFundamental (R : Type*) [CommRing R] :
    Module.Basis (List ℕ+) R (QSymSeries R) := by
  classical
  let toF := (basisQSymMonomial R).constr R (fundamentalQSymSeries R)
  let fromF := (basisQSymMonomial R).constr R fun α ↦
    ∑ γ ∈ (compsOfWeight (compWeight α)).filter (fun γ ↦ Coarsens γ α),
      ((-1 : R) ^ (γ.length - α.length)) • qsymMonomial R γ
  have htoF (α) : toF (qsymMonomial R α) = fundamentalQSymSeries R α := by
    simpa [toF] using (basisQSymMonomial R).constr_basis R (fundamentalQSymSeries R) α
  have hfromF (α) : fromF (qsymMonomial R α) =
      ∑ γ ∈ (compsOfWeight (compWeight α)).filter (fun γ ↦ Coarsens γ α),
        ((-1 : R) ^ (γ.length - α.length)) • qsymMonomial R γ := by
    simpa [fromF] using (basisQSymMonomial R).constr_basis R _ α
  have h₁ : toF.comp fromF = LinearMap.id := (basisQSymMonomial R).ext fun α ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, basisQSymMonomial_apply, hfromF,
      map_sum, map_smul, htoF]
    exact (qsymMonomial_eq_sum_fundamentalQSymSeries R α).symm
  have h₂ : fromF.comp toF = LinearMap.id := (basisQSymMonomial R).ext fun α ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, basisQSymMonomial_apply, htoF,
      fundamentalQSymSeries_def, map_sum, hfromF]
    exact sum_refinements_smul α (fun δ γ ↦ (-1 : R) ^ (δ.length - γ.length))
      fun δ ↦ sum_coarsenings_upper δ α
  exact (basisQSymMonomial R).map (LinearEquiv.ofLinearMap toF fromF h₁ h₂)

@[simp] theorem basisQSymFundamental_apply (R : Type*) [CommRing R] (α : List ℕ+) :
    basisQSymFundamental R α = fundamentalQSymSeries R α := by
  simp only [basisQSymFundamental, Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap]
  exact (basisQSymMonomial R).constr_basis R (fundamentalQSymSeries R) α

end NSym

module

public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.PadicInt
public import PaperLib.FieldTheory.PurelyInseparable.PBasis
public import PaperLib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Cohen Rings for Arbitrary Fields and Complete DVR Cardinalities

This module constructs Cohen rings under standard Lean axioms for arbitrary fields of prime
characteristic `p`
(Stacks Tag `0328`), combines them with `PowerSeries k` in characteristic zero to realize any field
`k` as the residue field of a complete characteristic-zero discrete valuation ring, and proves the
digit-expansion cardinality formula for arbitrary complete discrete valuation rings.

## Main declarations

* `Field.powSubfield`, `Field.powSubfieldEquiv`, `Field.isPIndependentSet_iff_linearIndependent`,
  `Field.isPBasis_iff_span`, `Field.exists_isPBasis`, `Field.IsPBasis.linearIndependent_pow`,
  `Field.IsPBasis.span_pow_eq_top`, `Field.IsPBasis.powBasis`, `Field.isPBasis_empty_zmod_two`,
  `Field.not_isPBasis_empty_ratFunc_zmod_two`.
* `WittVector.cohenTruncSubring`, `WittVector.exists_mem_cohenTruncSubring_coeff_eq`,
  `WittVector.mem_cohenTruncSubring_and_coeff_zero_eq_zero_iff`,
  `WittVector.cohenTruncSubring_truncate_surjective`, `WittVector.cohenSubring`,
  `WittVector.charZero_cohenSubring`, `WittVector.coeff_zero_eq_zero_iff_p_dvd_cohenSubring`,
  `WittVector.isUnit_iff_coeff_zero_ne_zero`, `WittVector.irreducible_p_cohenSubring`,
  `WittVector.isDiscreteValuationRing_cohenSubring`, `WittVector.cohenResidueEquiv`,
  `WittVector.isAdicComplete_cohenSubring`.
* `Field.exists_complete_dvr_charZero`, `IsDiscreteValuationRing.digitEquiv`,
  `IsDiscreteValuationRing.card_eq_card_residueField_pow_aleph0`,
  `IsDiscreteValuationRing.card_coset_pow_eq`.
-/

@[expose] public section

universe u

namespace Field

open PaperLib.Field hiding exists_isPBasis

section PBasis

/-- The `m`-th Frobenius power subfield `k^{p^m}` of a field `k` of prime characteristic `p`. -/
def powSubfield (k : Type u) [Field k] (p m : ℕ) [CharP k p] [Fact p.Prime] : Subfield k :=
  (iterateFrobenius k p m).fieldRange

theorem powSubfield_def (k : Type u) [Field k] (p m : ℕ) [CharP k p] [Fact p.Prime] :
    powSubfield k p m = (iterateFrobenius k p m).fieldRange := rfl

/-- Canonical ring isomorphism `k ≃+* powSubfield k p m` given by `a ↦ a ^ p ^ m`. -/
noncomputable def powSubfieldEquiv (k : Type u) [Field k] (p m : ℕ) [CharP k p] [Fact p.Prime] :
    k ≃+* powSubfield k p m :=
  RingEquiv.ofBijective (iterateFrobenius k p m).rangeRestrict
    ⟨fun a b hab ↦ (frobenius_inj k p).iterate m <| by
      rw [iterate_frobenius, iterate_frobenius]; exact Subtype.ext_iff.mp hab,
     fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

section PBasisVars

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

@[simp, grind =]
theorem mem_powSubfield_iff {m : ℕ} {x : k} : x ∈ powSubfield k p m ↔ ∃ a : k, a ^ p ^ m = x :=
  RingHom.mem_fieldRange

@[simp, grind =]
theorem powSubfield_zero : powSubfield k p 0 = ⊤ := by ext x; simp

/-- At exponent `1`, `Field.powSubfield k p 1` coincides with
`PaperLib.Field.frobeniusSubfield k p`. -/
theorem powSubfield_one_eq_frobeniusSubfield : powSubfield k p 1 = frobeniusSubfield k p := by
  ext x; simp [pow_one, mem_frobeniusSubfield_iff]

theorem powSubfield_antitone : Antitone (fun m ↦ powSubfield k p m) := fun m n hmn _ hx ↦ by
  obtain ⟨a, rfl⟩ := mem_powSubfield_iff.mp hx
  exact mem_powSubfield_iff.mpr
    ⟨a ^ p ^ (n - m), by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hmn]⟩

theorem pow_mem_powSubfield (a : k) (m : ℕ) : a ^ p ^ m ∈ powSubfield k p m := ⟨a, rfl⟩

@[simp, grind =]
theorem coe_powSubfieldEquiv_apply (m : ℕ) (a : k) :
    (powSubfieldEquiv k p m a : k) = a ^ p ^ m := rfl

@[simp, grind =]
theorem powSubfieldEquiv_symm_pow (m : ℕ) (x : powSubfield k p m) :
    ((powSubfieldEquiv k p m).symm x) ^ p ^ m = (x : k) := by
  simpa only [coe_powSubfieldEquiv_apply] using
    congrArg Subtype.val ((powSubfieldEquiv k p m).apply_symm_apply x)

private theorem pow_mem_powSubfield_one (x : k) : x ^ p ∈ powSubfield k p 1 :=
  ⟨x, by change x ^ p ^ 1 = x ^ p; rw [pow_one]⟩

protected theorem finsuppProd_divMod_eq {ι R : Type*} [CommMonoid R] (f : ι → R)
    (e : ι →₀ ℕ) (N : ℕ) :
    (e.prod fun b n ↦ f b ^ n) =
      ((e.mapRange (· / N) (Nat.zero_div N)).prod fun b n ↦ f b ^ n) ^ N *
        ((e.mapRange (· % N) (Nat.zero_mod N)).prod fun b n ↦ f b ^ n) := by
  have hq : ((e.mapRange (· / N) (Nat.zero_div N)).prod fun b n ↦ f b ^ n) ^ N =
      (e.mapRange (· / N) (Nat.zero_div N)).prod fun b n ↦ f b ^ (N * n) := by
    simp only [Finsupp.prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm]
  rw [hq, Finsupp.prod_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp),
    Finsupp.prod_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp),
    ← Finset.prod_mul_distrib]
  exact (Finset.prod_congr rfl fun b _ ↦ by
    simp only [Finsupp.mapRange_apply, ← pow_add, Nat.div_add_mod]).symm

private theorem adjoin_powSubfield_one_eq_span_bounded (B : Set k) :
    (IntermediateField.adjoin (powSubfield k p 1) B).toSubmodule =
      Submodule.span (powSubfield k p 1)
        (Set.range fun e : {e : B →₀ ℕ // ∀ b, e b < p} ↦ e.val.prod fun b n ↦ (b : k) ^ n) := by
  have halg : (IntermediateField.adjoin (powSubfield k p 1) B).toSubalgebra =
      Algebra.adjoin (powSubfield k p 1) B :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦
      ⟨Polynomial.X ^ p - Polynomial.C ⟨x ^ p, pow_mem_powSubfield_one x⟩,
        Polynomial.X_pow_sub_C_ne_zero hp.out.pos _, by simp [Subfield.algebraMap_ofSubfield]⟩
  change (IntermediateField.adjoin (powSubfield k p 1) B).toSubalgebra.toSubmodule = _
  rw [halg, Algebra.adjoin_eq_span]
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) (Submodule.span_mono ?_)
  · classical
    obtain ⟨e, rfl⟩ : ∃ e : B →₀ ℕ, (e.prod fun b n ↦ (b : k) ^ n) = x :=
      Submonoid.closure_induction (hx := hx)
        (fun b hb ↦ ⟨Finsupp.single ⟨b, hb⟩ 1, by simp⟩) ⟨0, by simp⟩
        (fun _ _ _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ⟨e₁ + e₂, by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), he₁, he₂]⟩)
    rw [Field.finsuppProd_divMod_eq Subtype.val e p]
    exact Submodule.smul_mem _ (⟨_, pow_mem_powSubfield_one _⟩ : powSubfield k p 1)
      (Submodule.subset_span ⟨⟨e.mapRange (· % p) (Nat.zero_mod p),
        fun _ ↦ by simp [Nat.mod_lt _ hp.out.pos]⟩, rfl⟩)
  · rintro _ ⟨⟨e, _⟩, rfl⟩
    exact Submonoid.prod_mem _ fun b _ ↦ pow_mem (Submonoid.subset_closure b.property) _

/-- Adjoining `B` to `k^p` equals `⊤` iff the `p`-bounded monomials span `k` over `k^p`. -/
theorem adjoin_powSubfield_one_eq_top_iff_span_eq_top (B : Set k) :
    IntermediateField.adjoin (powSubfield k p 1) B = ⊤ ↔
      Submodule.span (powSubfield k p 1)
        (Set.range fun e : {e : B →₀ ℕ // ∀ b, e b < p} ↦ e.val.prod fun b n ↦ (b : k) ^ n) =
            ⊤ := by
  rw [← adjoin_powSubfield_one_eq_span_bounded]
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ IntermediateField.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    change x ∈ (IntermediateField.adjoin (powSubfield k p 1) B).toSubmodule; rw [h]; trivial⟩⟩

/-- `Finsupp`-monomial characterization of `Field.IsPIndependentSet` over `powSubfield k p 1`. -/
theorem isPIndependentSet_iff_linearIndependent [ExpChar k p] (B : Set k) :
    IsPIndependentSet k p B ↔
      LinearIndependent (powSubfield k p 1)
        (fun e : {e : B →₀ ℕ // ∀ b, e b < p} ↦ e.val.prod fun b n ↦ (b : k) ^ n) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hsub : ∀ {n : ℕ} {f : PMonomialIndex p n → k},
      LinearIndependent (frobeniusSubfield k p) f ↔ LinearIndependent (powSubfield k p 1) f := by
    intro n f; rw [powSubfield_one_eq_frobeniusSubfield]
  constructor
  · intro hB; rw [linearIndependent_iff']; intro s g hsum e he; classical
    let U : Finset B := s.biUnion fun d ↦ d.val.support
    let embF : Fin U.card ↪ B := (U.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
    let bTuple : Fin U.card → k := fun j ↦ (embF j).val
    have hli_tuple := hsub.mp (isPIndependent_iff_linearIndependent.mp
      (hB U.card bTuple (Subtype.val_injective.comp embF.injective)
        (by rintro _ ⟨j, rfl⟩; exact (embF j).property)))
    let liftM : {d // d ∈ s} → PMonomialIndex p U.card :=
        fun d j ↦ ⟨d.val.val (embF j), d.val.property (embF j)⟩
    have hlift_prod : ∀ d : {d // d ∈ s},
        pMonomialEval (liftM d) bTuple = d.val.val.prod fun b n ↦ (b : k) ^ n := fun d ↦ by
      have hsupp : d.val.val.support ⊆ U :=
          fun x hx ↦ Finset.mem_biUnion.mpr ⟨d.val, d.property, hx⟩
      rw [Finsupp.prod_of_support_subset d.val.val hsupp _
          (fun _ _ ↦ pow_zero _), pMonomialEval_apply]
      exact Finset.prod_bij (fun j _ ↦ embF j) (fun j _ ↦ (U.equivFin.symm j).property)
        (fun _ _ _ _ h ↦ embF.injective h)
        (fun x hxU ↦ ⟨U.equivFin ⟨x, hxU⟩, Finset.mem_univ _, by simp [embF]⟩) (fun _ _ ↦ rfl)
    have hlift_inj : Function.Injective liftM := fun d₁ d₂ h ↦ Subtype.ext <| Subtype.ext <|
      Finsupp.ext fun x ↦ by
        by_cases hxU : x ∈ U
        · simpa [liftM, embF] using congrArg Fin.val (congrFun h (U.equivFin ⟨x, hxU⟩))
        · have hx₁ : x ∉ d₁.val.val.support :=
            fun hx ↦ hxU (Finset.mem_biUnion.mpr ⟨d₁.val, d₁.property, hx⟩)
          have hx₂ : x ∉ d₂.val.val.support :=
              fun hx ↦ hxU (Finset.mem_biUnion.mpr ⟨d₂.val, d₂.property, hx⟩)
          rw [Finsupp.notMem_support_iff.mp hx₁, Finsupp.notMem_support_iff.mp hx₂]
    have hli_sub : LinearIndependent (powSubfield k p 1)
        (fun d : {d // d ∈ s} ↦ d.val.val.prod fun b n ↦ (b : k) ^ n) := by
      simpa only [Function.comp_def, hlift_prod] using hli_tuple.comp liftM hlift_inj
    exact linearIndependent_iff'.mp hli_sub Finset.univ (fun d ↦ g d.val)
      (by rw [Finset.univ_eq_attach,
        Finset.sum_attach s fun d ↦ g d • (d.val.prod fun b n ↦ (b : k) ^ n)]; exact hsum)
      ⟨e, he⟩ (Finset.mem_univ _)
  · intro hli n b hb_inj hb_sub
    refine isPIndependent_iff_linearIndependent.mpr (hsub.mpr ?_)
    let emb : Fin n ↪ B := ⟨fun j ↦ ⟨b j, hb_sub (Set.mem_range_self j)⟩,
      fun i j h ↦ hb_inj (congrArg Subtype.val h)⟩
    let toBounded : PMonomialIndex p n → {e : B →₀ ℕ // ∀ x, e x < p} := fun m ↦
      ⟨(Finsupp.equivFunOnFinite.symm fun j ↦ (m j : ℕ)).embDomain emb, fun x ↦ by
        classical
        by_cases hx : x ∈ Set.range emb
        · obtain ⟨j, rfl⟩ := hx; rw [Finsupp.embDomain_apply_self]; simp
        · rw [Finsupp.embDomain_of_notMem_range]; exacts [hp.out.pos, hx]⟩
    have hto_inj : Function.Injective toBounded := fun m₁ m₂ h ↦ funext fun j ↦ Fin.ext <| by
      simpa [toBounded] using congrArg (fun e : {e : B →₀ ℕ // ∀ x, e x < p} ↦ e.val (emb j)) h
    have hcomp : (fun m : PMonomialIndex p n ↦ pMonomialEval m b) =
        (fun e : {e : B →₀ ℕ // ∀ x, e x < p} ↦ e.val.prod fun x s ↦ (x : k) ^ s) ∘ toBounded := by
      ext m; dsimp only [Function.comp_apply, toBounded]
      rw [Finsupp.prod_embDomain,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        pMonomialEval_apply]
      exact Finset.prod_congr rfl fun j _ ↦ by simp; rfl
    rw [hcomp]; exact hli.comp toBounded hto_inj

/-- Span characterization of `Field.IsPBasis` over `powSubfield k p 1`. -/
theorem isPBasis_iff_span [ExpChar k p] (B : Set k) :
    IsPBasis k p B ↔
      LinearIndependent (powSubfield k p 1)
          (fun e : {e : B →₀ ℕ // ∀ b, e b < p} ↦ e.val.prod fun b n ↦ (b : k) ^ n) ∧
        Submodule.span (powSubfield k p 1)
          (Set.range fun e : {e : B →₀ ℕ // ∀ b, e b < p} ↦ e.val.prod fun b n ↦ (b : k) ^ n) =
          ⊤ := by
  have hadj : frobeniusAdjoin k p B = ⊤ ↔ IntermediateField.adjoin (powSubfield k p 1) B = ⊤ := by
    rw [frobeniusAdjoin_def, powSubfield_one_eq_frobeniusSubfield]
  rw [isPBasis_iff, isPIndependentSet_iff_linearIndependent, hadj,
    adjoin_powSubfield_one_eq_top_iff_span_eq_top]

omit hp [CharP k p] in
private theorem isPIndependentSet_sUnion_chain [ExpChar k p] {c : Set (Set k)}
    (hc : ∀ B ∈ c, IsPIndependentSet k p B) (hchain : IsChain (· ⊆ ·) c) :
    IsPIndependentSet k p (⋃₀ c) := by
  intro n b hb_inj hb_sub
  by_cases hne : c.Nonempty
  · have hfin : ∃ B ∈ c, Set.range b ⊆ B := by
      induction n with
      | zero => obtain ⟨B₀, hB₀⟩ := hne; exact ⟨B₀, hB₀, by simp⟩
      | succ m ih =>
        obtain ⟨B₁, hB₁, hsub₁⟩ := ih (b ∘ Fin.castSucc) (hb_inj.comp (Fin.castSucc_injective m))
          (by rintro _ ⟨i, rfl⟩; exact hb_sub ⟨i.castSucc, rfl⟩)
        obtain ⟨B₂, hB₂, hb₂⟩ := Set.mem_sUnion.mp (hb_sub ⟨Fin.last m, rfl⟩)
        rcases hchain.total hB₁ hB₂ with h12 | h21
        · exact ⟨B₂, hB₂, by
            rintro _ ⟨i, rfl⟩; exact Fin.lastCases hb₂ (fun j ↦ h12 (hsub₁ ⟨j, rfl⟩)) i⟩
        · exact ⟨B₁, hB₁, by
            rintro _ ⟨i, rfl⟩; exact Fin.lastCases (h21 hb₂) (fun j ↦ hsub₁ ⟨j, rfl⟩) i⟩
    obtain ⟨B, hBc, hBsub⟩ := hfin; exact hc B hBc n b hb_inj hBsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sUnion_empty] at hb_sub
    exact isPIndependentSet_empty n b hb_inj hb_sub

omit [CharP k p] in
private theorem isPIndependentSet_insert [ExpChar k p] {B : Set k} (hB : IsPIndependentSet k p B)
    {a : k} (ha : a ∉ frobeniusAdjoin k p B) :
    IsPIndependentSet k p (insert a B) := by
  intro n b hb_inj hb_sub
  by_cases ha_mem : a ∈ Set.range b
  · obtain ⟨i, rfl⟩ := ha_mem
    rcases n with _ | m
    · exact Fin.elim0 i
    · let b' : Fin m → k := b ∘ i.succAbove
      have hb'_sub : Set.range b' ⊆ B := by
        rintro _ ⟨j, rfl⟩
        exact (hb_sub (Set.mem_range_self (i.succAbove j))).resolve_left
          fun h_eq ↦ Fin.succAbove_ne i j (hb_inj h_eq)
      have hsnoc : IsPIndependent k p (Fin.snoc b' (b i)) :=
        isPIndependent_snoc_iff.mpr ⟨hB m b' (hb_inj.comp Fin.succAbove_right_injective) hb'_sub,
          fun h ↦ ha (IntermediateField.adjoin.mono _ _ _ hb'_sub h)⟩
      have hrange : Set.range (Fin.snoc b' (b i)) = Set.range b := by
        rw [Fin.range_snoc]; ext x
        simp only [Set.mem_insert_iff, Set.mem_range, b', Function.comp_apply]
        refine ⟨by rintro (rfl | ⟨j, rfl⟩); exacts [⟨i, rfl⟩, ⟨i.succAbove j, rfl⟩], ?_⟩
        rintro ⟨k, hk⟩; rcases eq_or_ne k i with rfl | hne
        · exact Or.inl hk.symm
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; exact Or.inr ⟨j, hk⟩
      rw [isPIndependent_iff_finrank_eq_pow] at hsnoc ⊢; rwa [← hrange]
  · exact hB n b hb_inj fun x hx ↦ (hb_sub hx).resolve_left fun hxa ↦ ha_mem (hxa ▸ hx)

end PBasisVars

/-- **Existence of a `p`-basis (Teichmüller)**: every field `k` of prime characteristic `p`
admits a `p`-basis `B : Set k` (`Field.IsPBasis k p B`). -/
theorem exists_isPBasis (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    let _ : ExpChar k p := ExpChar.prime hp.out
    ∃ B : Set k, IsPBasis k p B := by
  let _ : ExpChar k p := ExpChar.prime hp.out
  obtain ⟨B, hB, hmax⟩ := zorn_subset {B : Set k | IsPIndependentSet k p B}
    fun c hc hchain ↦ ⟨⋃₀ c, isPIndependentSet_sUnion_chain hc hchain,
      fun _ ↦ Set.subset_sUnion_of_mem⟩
  refine ⟨B, hB, ?_⟩; by_contra htop
  obtain ⟨a, ha⟩ : ∃ a : k, a ∉ frobeniusAdjoin k p B := by
    by_contra! hall; exact htop (IntermediateField.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
  exact (fun h ↦ ha (IntermediateField.subset_adjoin _ _ h))
    (hmax (isPIndependentSet_insert hB ha) (Set.subset_insert a B) (Set.mem_insert a B))

private noncomputable def divModBoundedEquiv {α : Type*} (p : ℕ) [hp : Fact p.Prime] (B : Set α)
    (m : ℕ) :
    {e : B →₀ ℕ // ∀ b, e b < p ^ (m + 1)} ≃
      {q : B →₀ ℕ // ∀ b, q b < p ^ m} × {r : B →₀ ℕ // ∀ b, r b < p} where
  toFun e :=
    (⟨e.val.mapRange (· / p) (Nat.zero_div p), fun b ↦ by
      rw [Finsupp.mapRange_apply, Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]; exact e.property
          b⟩,
     ⟨e.val.mapRange (· % p) (Nat.zero_mod p), fun b ↦ by
      rw [Finsupp.mapRange_apply]; exact Nat.mod_lt _ hp.out.pos⟩)
  invFun qr :=
    ⟨qr.1.val.mapRange (p * ·) (mul_zero p) + qr.2.val, fun b ↦ by
      rw [add_apply, Finsupp.mapRange_apply, pow_succ']
      calc p * qr.1.val b + qr.2.val b < p * qr.1.val b + p :=
          Nat.add_lt_add_left (qr.2.property b) _
        _ = p * (qr.1.val b + 1) := (mul_add_one p _).symm
        _ ≤ p * p ^ m := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (qr.1.property b))⟩
  left_inv e := by ext b; simp [Nat.div_add_mod]
  right_inv := fun ⟨q, r⟩ ↦ by
    ext1 <;> ext b <;> simp only [Finsupp.mapRange_apply, add_apply]
    · rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (r.property b), add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r.property b)]

private theorem prod_divModBoundedEquiv_symm {R : Type*} [CommMonoid R] (p : ℕ) [Fact p.Prime]
    (B : Set R) (m : ℕ) (q : {q : B →₀ ℕ // ∀ b, q b < p ^ m}) (r : {r : B →₀ ℕ // ∀ b, r b < p}) :
    (((divModBoundedEquiv p B m).symm (q, r)).val.prod fun b n ↦ (b : R) ^ n) =
      (q.val.prod fun b n ↦ (b : R) ^ n) ^ p * (r.val.prod fun b n ↦ (b : R) ^ n) := by
  change ((q.val.mapRange (p * ·) (mul_zero p) + r.val).prod fun b n ↦ (b : R) ^ n) = _
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; congr 1
  have hq : (q.val.prod fun b n ↦ (b : R) ^ n) ^ p = q.val.prod fun b n ↦ (b : R) ^ (p * n) := by
    simp only [Finsupp.prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm]
  rw [hq, Finsupp.prod_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

section PBasisPow

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- The unique `p`-th root in `powSubfield k p m` of an element of `powSubfield k p (m + 1)`. -/
protected noncomputable def pthRootPowSubfield (m : ℕ) (c : powSubfield k p (m + 1)) :
    powSubfield k p m :=
  ⟨(powSubfieldEquiv k p 1).symm ⟨(c : k), powSubfield_antitone
      (Nat.le_add_left 1 m) c.property⟩, by
    obtain ⟨a, ha⟩ := mem_powSubfield_iff.mp c.property
    refine mem_powSubfield_iff.mpr ⟨a, (frobenius_inj k p) ?_⟩
    change (a ^ p ^ m) ^ p = _ ^ p
    have h1 : (((powSubfieldEquiv k p 1).symm
        ⟨(c : k), powSubfield_antitone (Nat.le_add_left 1 m) c.property⟩) ^ p) = (c : k) := by
      simpa only [pow_one] using
        powSubfieldEquiv_symm_pow 1 ⟨(c : k), powSubfield_antitone (Nat.le_add_left 1 m) c.property⟩
    rw [← pow_mul, ← pow_succ, ha, h1]⟩

protected theorem pthRootPowSubfield_pow (m : ℕ) (c : powSubfield k p (m + 1)) :
    (Field.pthRootPowSubfield m c : k) ^ p = (c : k) := by
  simpa only [Field.pthRootPowSubfield, pow_one] using
    powSubfieldEquiv_symm_pow 1 ⟨(c : k), powSubfield_antitone (Nat.le_add_left 1 m) c.property⟩

/-- Over a `p`-basis `B` of `k`, the `p^m`-bounded monomials are linearly independent over
`powSubfield k p m`. -/
theorem IsPBasis.linearIndependent_pow [ExpChar k p] {B : Set k} (hB : IsPBasis k p B) (m : ℕ) :
    LinearIndependent (powSubfield k p m)
      (fun e : {e : B →₀ ℕ // ∀ b, e b < p ^ m} ↦ e.val.prod fun b n ↦ (b : k) ^ n) := by
  induction m with
  | zero =>
    let e₀ : {e : B →₀ ℕ // ∀ b, e b < p ^ 0} := ⟨0, fun _ ↦ by simp⟩
    have huniq : ∀ j, j = e₀ :=
        fun j ↦ Subtype.ext (Finsupp.ext fun b ↦ Nat.lt_one_iff.mp (j.property b))
    rw [linearIndependent_iff']; intro s g hsum e he
    have hs : s = {e₀} := by
      ext j; rw [huniq j, Finset.mem_singleton]; exact ⟨fun _ ↦ rfl, fun _ ↦ huniq e ▸ he⟩
    rw [hs, Finset.sum_singleton, show e₀.val = 0 from rfl, Finsupp.prod_zero_index,
      smul_eq_zero] at hsum
    simpa [huniq e, one_ne_zero] using hsum
  | succ m ih =>
    let _ : Algebra (powSubfield k p (m + 1)) (powSubfield k p 1) :=
      RingHom.toAlgebra (Subfield.inclusion (powSubfield_antitone (Nat.le_add_left 1 m)))
    let _ : IsScalarTower (powSubfield k p (m + 1)) (powSubfield k p 1) k :=
      IsScalarTower.of_algebraMap_eq' rfl
    have hli_q : LinearIndependent (powSubfield k p (m + 1))
        (fun q : {q : B →₀ ℕ // ∀ b, q b < p ^ m} ↦
          (⟨(q.val.prod fun b n ↦ (b : k) ^ n) ^ p, pow_mem_powSubfield_one _⟩ :
            powSubfield k p 1)) := by
      rw [linearIndependent_iff']; intro s g hsum q hq
      have hval : ∑ q' ∈ s, (g q' : k) * (q'.val.prod fun b n ↦ (b : k) ^ n) ^ p = 0 := by
        have h0 := congrArg (powSubfield k p 1).subtype hsum
        rw [map_sum, map_zero] at h0; exact h0
      have hsum_k : ∑ q' ∈ s, Field.pthRootPowSubfield m (g q') •
          (q'.val.prod fun b n ↦ (b : k) ^ n) = 0 := (frobenius_inj k p) <| by
        rw [frobenius_def, map_zero, sum_pow_char, ← hval]
        exact Finset.sum_congr rfl fun q' _ ↦ by
          change ((Field.pthRootPowSubfield m (g q') : k) * _) ^ p = _
          rw [mul_pow, Field.pthRootPowSubfield_pow]
      have hq₀ := linearIndependent_iff'.mp ih s _ hsum_k q hq
      exact Subtype.ext <| by
        rw [← Field.pthRootPowSubfield_pow m (g q), hq₀, ZeroMemClass.coe_zero,
          zero_pow hp.out.ne_zero]; rfl
    have hli_smul := linearIndependent_smul hli_q
      ((isPIndependentSet_iff_linearIndependent B).mp hB.1)
    exact (linearIndependent_equiv' (divModBoundedEquiv p B m) (by
      ext e; change ((divModBoundedEquiv p B m e).1.val.prod fun b n ↦ (b : k) ^ n) ^ p *
        ((divModBoundedEquiv p B m e).2.val.prod fun b n ↦ (b : k) ^ n) = _
      rw [← prod_divModBoundedEquiv_symm p B m (divModBoundedEquiv p B m e).1
        (divModBoundedEquiv p B m e).2, Prod.mk.eta, Equiv.symm_apply_apply])).mpr hli_smul

/-- Over a `p`-basis `B` of `k`, the `p^m`-bounded monomials span `k` over `powSubfield k p m`. -/
theorem IsPBasis.span_pow_eq_top [ExpChar k p] {B : Set k} (hB : IsPBasis k p B) (m : ℕ) :
    Submodule.span (powSubfield k p m)
      (Set.range fun e : {e : B →₀ ℕ // ∀ b, e b < p ^ m} ↦ e.val.prod fun b n ↦ (b : k) ^ n) =
      ⊤ := by
  induction m with
  | zero =>
    rw [eq_top_iff]; intro x _
    have hx : x = (⟨x, by rw [powSubfield_zero]; trivial⟩ : powSubfield k p 0) •
        ((0 : B →₀ ℕ).prod fun b n ↦ (b : k) ^ n) := by
      change x = x * _; rw [Finsupp.prod_zero_index, mul_one]
    rw [hx]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, fun _ ↦ by simp⟩, rfl⟩)
  | succ m ih =>
    have hspan1 := (isPBasis_iff_span B).mp hB |>.2
    rw [eq_top_iff]; intro x _
    obtain ⟨fr, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (show x ∈ Submodule.span (powSubfield k p 1) _ by rw [hspan1]; trivial)
    refine Submodule.sum_mem _ fun r _ ↦ ?_; dsimp only
    obtain ⟨a, ha⟩ := mem_powSubfield_iff.mp (fr r).property
    obtain ⟨fq, hfq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (show a ∈ Submodule.span (powSubfield k p m) _ by rw [ih]; trivial)
    have hfr_eq : (fr r) • (r.val.prod fun b n ↦ (b : k) ^ n) =
        ∑ q ∈ fq.support, ((fq q : k) ^ p * (q.val.prod fun b n ↦ (b : k) ^ n) ^ p) *
          (r.val.prod fun b n ↦ (b : k) ^ n) := by
      change (fr r : k) * _ = _
      rw [← Finset.sum_mul, ← ha, pow_one, ← hfq, Finsupp.sum, sum_pow_char]
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ mul_pow (fq q : k) _ p
    rw [hfr_eq]; refine Submodule.sum_mem _ fun q _ ↦ ?_
    obtain ⟨s₀, hs₀⟩ := mem_powSubfield_iff.mp (fq q).property
    rw [mul_assoc, ← prod_divModBoundedEquiv_symm p B m q r]
    exact Submodule.smul_mem _
      (⟨(fq q : k) ^ p, mem_powSubfield_iff.mpr ⟨s₀, by rw [pow_succ, pow_mul, hs₀]⟩⟩ :
        powSubfield k p (m + 1))
      (Submodule.subset_span ⟨(divModBoundedEquiv p B m).symm (q, r), rfl⟩)

/-- Canonical `powSubfield k p m`-basis of `k` attached to a `p`-basis `B` of `k`. -/
noncomputable def IsPBasis.powBasis [ExpChar k p] {B : Set k} (hB : IsPBasis k p B) (m : ℕ) :
    Module.Basis {e : B →₀ ℕ // ∀ b, e b < p ^ m} (powSubfield k p m) k :=
  Module.Basis.mk (Field.IsPBasis.linearIndependent_pow hB m)
    (Field.IsPBasis.span_pow_eq_top hB m).ge

@[simp, grind =]
theorem IsPBasis.powBasis_apply [ExpChar k p] {B : Set k} (hB : IsPBasis k p B) (m : ℕ)
    (e : {e : B →₀ ℕ // ∀ b, e b < p ^ m}) :
    Field.IsPBasis.powBasis hB m e = e.val.prod fun b n ↦ (b : k) ^ n :=
  Module.Basis.mk_apply _ _ e

end PBasisPow

end PBasis

section Witnesses

/-- Over the finite perfect field `ZMod 2`, the empty set is a `2`-basis. -/
theorem isPBasis_empty_zmod_two : IsPBasis (ZMod 2) 2 (∅ : Set (ZMod 2)) :=
  isPBasis_empty_of_surjective_frobenius fun x ↦ ⟨x, ZMod.pow_card x⟩

/-- Over the imperfect field `RatFunc (ZMod 2)`, the empty set is not a `2`-basis. -/
theorem not_isPBasis_empty_ratFunc_zmod_two :
    ¬ IsPBasis (RatFunc (ZMod 2)) 2 (∅ : Set (RatFunc (ZMod 2))) := by
  rintro ⟨_, htop⟩
  have hX : (RatFunc.X : RatFunc (ZMod 2)) ∈ frobeniusAdjoin (RatFunc (ZMod 2)) 2 ∅ := by
    rw [htop]; trivial
  rw [frobeniusAdjoin_empty] at hX; obtain ⟨⟨y, hy⟩, hy_eq⟩ := hX
  exact X_notMem_frobeniusSubfield_ratFunc_zmod 2 (hy_eq ▸ hy)

end Witnesses

end Field

namespace WittVector

section CohenRing

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]

private noncomputable def powTruncSubring (n m : ℕ) : Subring (TruncatedWittVector p n k) :=
  (TruncatedWittVector.frobeniusEnd (p := p) (n := n) (R := k) ^ m).range

private theorem mem_powTruncSubring_iff {n m : ℕ} {x : TruncatedWittVector p n k} :
    x ∈ powTruncSubring (p := p) n m ↔ ∀ i : Fin n, x.coeff i ∈ Field.powSubfield k p m := by
  have hpow : ∀ (r : ℕ) (z : TruncatedWittVector p n k) (i : Fin n),
      ((TruncatedWittVector.frobeniusEnd (p := p) (n := n) (R := k) ^ r) z).coeff i =
        z.coeff i ^ p ^ r := fun r ↦ by
    induction r with
    | zero => intro z i; simp
    | succ r ih =>
      intro z i; rw [pow_succ', RingHom.coe_mul, Function.comp_apply,
        TruncatedWittVector.coeff_frobeniusEnd, ih, ← pow_mul, ← pow_succ]
  refine ⟨fun ⟨z, hz⟩ i ↦ Field.mem_powSubfield_iff.mpr ⟨z.coeff i, by rw [← hz, hpow]⟩, fun h ↦ ?_⟩
  choose f hf using fun i : Fin n ↦ Field.mem_powSubfield_iff.mp (h i)
  exact ⟨TruncatedWittVector.mk p f, TruncatedWittVector.ext fun i ↦ by
    rw [hpow, TruncatedWittVector.coeff_mk, hf]⟩

variable (p) in
/-- The `n`-th **truncated Cohen subring** `C_n(B) ≤ W_n(k)` attached to `B : Set k`. -/
noncomputable def cohenTruncSubring (B : Set k) (n : ℕ) : Subring (TruncatedWittVector p n k) :=
  Subring.closure ({x : TruncatedWittVector p n k |
    ∀ i : Fin n, x.coeff i ∈ Field.powSubfield k p (n - 1)} ∪
    (TruncatedWittVector.teichmuller (p := p) (n := n) '' B))

theorem cohenTruncSubring_def (B : Set k) (n : ℕ) :
    cohenTruncSubring p B n = Subring.closure ({x : TruncatedWittVector p n k |
      ∀ i : Fin n, x.coeff i ∈ Field.powSubfield k p (n - 1)} ∪
      (TruncatedWittVector.teichmuller (p := p) (n := n) '' B)) := rfl

theorem mem_cohenTruncSubring_of_forall_coeff_mem {B : Set k} {n : ℕ}
    {x : TruncatedWittVector p n k}
    (hx : ∀ i : Fin n, x.coeff i ∈ Field.powSubfield k p (n - 1)) :
    x ∈ cohenTruncSubring p B n :=
  Subring.subset_closure (Or.inl hx)

theorem teichmuller_mem_cohenTruncSubring {B : Set k} {n : ℕ} {b : k} (hb : b ∈ B) :
    TruncatedWittVector.teichmuller (p := p) (n := n) b ∈ cohenTruncSubring p B n :=
  Subring.subset_closure (Or.inr ⟨b, hb, rfl⟩)

@[simp, grind =]
theorem cohenTruncSubring_one_eq_top (B : Set k) : cohenTruncSubring p B 1 = ⊤ := by
  rw [eq_top_iff]; intro x _; refine mem_cohenTruncSubring_of_forall_coeff_mem fun i ↦ ?_
  rw [Fin.eq_zero i, Nat.sub_self, Field.powSubfield_zero]; trivial

private theorem trunc_mul_p_coeff_zero {n : ℕ} [NeZero n] (x : TruncatedWittVector p n k) :
    (x * (p : TruncatedWittVector p n k)).coeff 0 = 0 := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n k x
  rw [← map_natCast (WittVector.truncate n) p, ← map_mul, WittVector.coeff_truncate, Fin.val_zero,
    WittVector.mul_charP_coeff_zero]

private theorem trunc_mul_p_coeff_succ {n : ℕ} (x : TruncatedWittVector p n k) {j : ℕ}
    (hj : j + 1 < n) :
    (x * (p : TruncatedWittVector p n k)).coeff ⟨j + 1, hj⟩ =
      (x.coeff ⟨j, Nat.lt_of_succ_lt hj⟩) ^ p := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n k x
  rw [← map_natCast (WittVector.truncate n) p, ← map_mul, WittVector.coeff_truncate,
    WittVector.mul_charP_coeff_succ, WittVector.coeff_truncate]

private theorem teichmuller_prod_coeff_zero {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {B : Set R} (e : B →₀ ℕ) :
    (e.prod fun b m ↦ TruncatedWittVector.teichmuller (p := p) (n := n) (b : R) ^ m).coeff 0 =
      e.prod fun b m ↦ (b : R) ^ m := by
  simpa only [TruncatedWittVector.constantCoeff_apply, map_pow,
    TruncatedWittVector.coeff_teichmuller_zero] using
    map_finsuppProd (TruncatedWittVector.constantCoeff (p := p) (n := n) (A := R)) e
      fun b m ↦ TruncatedWittVector.teichmuller (p := p) (n := n) (b : R) ^ m

private theorem teichmuller_prod_mem_cohenTruncSubring {n : ℕ} {B : Set k} (e : B →₀ ℕ) :
    (e.prod fun b m ↦ TruncatedWittVector.teichmuller (p := p) (n := n) (b : k) ^ m) ∈
      cohenTruncSubring p B n :=
  Subring.prod_mem _ fun b _ ↦ pow_mem (teichmuller_mem_cohenTruncSubring b.property) _

private theorem teichmuller_mem_powTruncSubring_of_mem {n m : ℕ} {a : k}
    (ha : a ∈ Field.powSubfield k p m) :
    TruncatedWittVector.teichmuller (p := p) (n := n) a ∈ powTruncSubring (p := p) n m := by
  rw [mem_powTruncSubring_iff]; intro i
  by_cases hi : (i : ℕ) = 0
  · have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt i.is_lt)⟩
    rwa [show i = 0 from Fin.ext hi, TruncatedWittVector.coeff_teichmuller_zero]
  · rw [TruncatedWittVector.coeff_teichmuller_of_ne_zero a hi]; exact zero_mem _

private theorem exists_mul_p_eq_of_coeff_zero_eq_zero {n r : ℕ} [NeZero n]
    {d : TruncatedWittVector p n k}
    (hd : ∀ i : Fin n, d.coeff i ∈ Field.powSubfield k p (r + 1)) (hd0 : d.coeff 0 = 0) :
    ∃ z : TruncatedWittVector p n k,
      (∀ j : Fin n, z.coeff j ∈ Field.powSubfield k p r) ∧
        (p : TruncatedWittVector p n k) * z = d := by
  let z : TruncatedWittVector p n k := TruncatedWittVector.mk p fun j ↦
    if hj : (j : ℕ) + 1 < n then
      (Field.pthRootPowSubfield r ⟨d.coeff ⟨(j : ℕ) + 1, hj⟩, hd ⟨(j : ℕ) + 1, hj⟩⟩ : k)
    else 0
  refine ⟨z, fun j ↦ ?_, ?_⟩
  · rw [TruncatedWittVector.coeff_mk]; split_ifs with hj
    · exact (Field.pthRootPowSubfield r ⟨d.coeff ⟨(j : ℕ) + 1, hj⟩, hd ⟨(j : ℕ) + 1, hj⟩⟩).property
    · exact zero_mem _
  · rw [mul_comm]; ext ⟨i, hi⟩
    cases i with
    | zero => change (z * _).coeff 0 = d.coeff 0; rw [trunc_mul_p_coeff_zero, hd0]
    | succ j =>
      rw [trunc_mul_p_coeff_succ z hi, TruncatedWittVector.coeff_mk, dite_eq_left hi,
        Field.pthRootPowSubfield_pow]

/-- **Coordinate matching lemma**: over a `p`-basis `B` of `k`, for `r < n` and
`y ∈ W_n(k^{p^r})`, some `u ∈ cohenTruncSubring p B n` matches `y` on all coordinates `i ≤ r`. -/
theorem exists_mem_cohenTruncSubring_coeff_eq [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) {n r : ℕ} (hr : r < n) {y : TruncatedWittVector p n k}
    (hy : ∀ i : Fin n, y.coeff i ∈ Field.powSubfield k p r) :
    ∃ u ∈ cohenTruncSubring p B n, ∀ i : Fin n, (i : ℕ) ≤ r → u.coeff i = y.coeff i := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le r |>.trans_lt hr)⟩
  induction r generalizing y with
  | zero =>
    obtain ⟨a, ha⟩ := Field.mem_powSubfield_iff.mp (hy 0)
    let repr := (Field.IsPBasis.powBasis hB (n - 1)).repr a
    let v : TruncatedWittVector p n k := ∑ e ∈ repr.support,
      TruncatedWittVector.teichmuller (p := p) (n := n) (repr e : k) *
        (e.val.prod fun b s ↦ TruncatedWittVector.teichmuller (p := p) (n := n) (b : k) ^ s)
    have hv_cohen : v ∈ cohenTruncSubring p B n := sum_mem fun e _ ↦ mul_mem
      (mem_cohenTruncSubring_of_forall_coeff_mem
        (mem_powTruncSubring_iff.mp (teichmuller_mem_powTruncSubring_of_mem (repr e).property)))
      (teichmuller_prod_mem_cohenTruncSubring e.val)
    have hv0 : v.coeff 0 = y.coeff 0 := by
      have ha_repr : ∑ e ∈ repr.support, (repr e : k) * (e.val.prod fun b s ↦ (b : k) ^ s) = a := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Field.IsPBasis.powBasis_apply,
          Algebra.smul_def, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype] using
          (Field.IsPBasis.powBasis hB (n - 1)).linearCombination_repr a
      rw [← ha, pow_zero, pow_one, ← ha_repr]
      simp only [v, ← TruncatedWittVector.constantCoeff_apply, map_sum, map_mul]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.coeff_teichmuller_zero,
          TruncatedWittVector.constantCoeff_apply, teichmuller_prod_coeff_zero]
    exact ⟨v, hv_cohen, fun i hi ↦ by rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero hi), hv0]⟩
  | succ r ih =>
    obtain ⟨a, ha⟩ := Field.mem_powSubfield_iff.mp (hy 0)
    let m := n - 2 - r
    have hm_add : m + (r + 1) = n - 1 := by omega
    let repr := (Field.IsPBasis.powBasis hB m).repr a
    let v : TruncatedWittVector p n k := ∑ e ∈ repr.support,
      TruncatedWittVector.teichmuller (p := p) (n := n) ((repr e : k) ^ p ^ (r + 1)) *
        (e.val.prod fun b s ↦ TruncatedWittVector.teichmuller (p := p) (n := n) (b : k) ^ s) ^
          p ^ (r + 1)
    have hv_cohen : v ∈ cohenTruncSubring p B n := by
      refine sum_mem fun e _ ↦ mul_mem ?_ (pow_mem (teichmuller_prod_mem_cohenTruncSubring e.val) _)
      obtain ⟨c₀, hc₀⟩ := Field.mem_powSubfield_iff.mp (repr e).property
      exact mem_cohenTruncSubring_of_forall_coeff_mem (mem_powTruncSubring_iff.mp
        (teichmuller_mem_powTruncSubring_of_mem
          (Field.mem_powSubfield_iff.mpr ⟨c₀, by rw [← hc₀, ← pow_mul, ← pow_add, hm_add]⟩)))
    have hv_pow : v ∈ powTruncSubring (p := p) n (r + 1) := by
      refine sum_mem fun e _ ↦ mul_mem
        (teichmuller_mem_powTruncSubring_of_mem (Field.pow_mem_powSubfield _ _)) ?_
      rw [show (e.val.prod fun b s ↦ TruncatedWittVector.teichmuller (p := p) (n :=
          n) (b : k) ^ s) ^
          p ^ (r + 1) = TruncatedWittVector.teichmuller (p := p) (n := n)
            ((e.val.prod fun b s ↦ (b : k) ^ s) ^ p ^ (r + 1)) by
        rw [map_pow, map_finsuppProd]; simp only [map_pow]]
      exact teichmuller_mem_powTruncSubring_of_mem (Field.pow_mem_powSubfield _ _)
    have hv0 : v.coeff 0 = y.coeff 0 := by
      have ha_repr : ∑ e ∈ repr.support, (repr e : k) * (e.val.prod fun b s ↦ (b : k) ^ s) = a := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Field.IsPBasis.powBasis_apply,
          Algebra.smul_def, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype] using
          (Field.IsPBasis.powBasis hB m).linearCombination_repr a
      have hc : v.coeff 0 = ∑ e ∈ repr.support,
          (repr e : k) ^ p ^ (r + 1) * (e.val.prod fun b s ↦ (b : k) ^ s) ^ p ^ (r + 1) := by
        simp only [v, ← TruncatedWittVector.constantCoeff_apply, map_sum, map_mul, map_pow]
        exact Finset.sum_congr rfl fun e _ ↦ by
          rw [TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.coeff_teichmuller_zero,
            TruncatedWittVector.constantCoeff_apply, teichmuller_prod_coeff_zero]
      rw [hc, ← ha]; simp_rw [← mul_pow]; rw [← sum_pow_char_pow, ha_repr]
    let d := y - v
    have hd_pow : ∀ i : Fin n, d.coeff i ∈ Field.powSubfield k p (r + 1) :=
      mem_powTruncSubring_iff.mp (sub_mem (mem_powTruncSubring_iff.mpr hy) hv_pow)
    have hd0 : d.coeff 0 = 0 := by
      rw [← TruncatedWittVector.constantCoeff_apply, map_sub,
        TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.constantCoeff_apply, hv0,
        sub_self]
    obtain ⟨z, hz_pow, hzp⟩ := exists_mul_p_eq_of_coeff_zero_eq_zero hd_pow hd0
    obtain ⟨w, hw_cohen, hw_eq⟩ := ih (Nat.lt_of_succ_lt hr) hz_pow
    refine ⟨v + (p : TruncatedWittVector p n k) * w,
      add_mem hv_cohen (mul_mem (natCast_mem _ p) hw_cohen), fun i hi ↦ ?_⟩
    have hwd : TruncatedWittVector.truncate (Nat.succ_le_of_lt hr)
        ((p : TruncatedWittVector p n k) * w) =
        TruncatedWittVector.truncate (Nat.succ_le_of_lt hr) d := by
      ext ⟨j, hj⟩
      rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate, mul_comm]
      rcases j with _ | j'
      · change (w * _).coeff 0 = d.coeff 0; rw [trunc_mul_p_coeff_zero, hd0]
      · have hj_n : j' + 1 < n := lt_of_lt_of_le hj (Nat.succ_le_of_lt hr)
        change (w * _).coeff ⟨j' + 1, hj_n⟩ = d.coeff ⟨j' + 1, hj_n⟩
        rw [trunc_mul_p_coeff_succ w hj_n,
          hw_eq ⟨j', Nat.lt_of_succ_lt hj_n⟩ (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ hj)),
          ← trunc_mul_p_coeff_succ z hj_n, mul_comm z, hzp]
    have hc := congrArg (TruncatedWittVector.coeff ⟨i, Nat.lt_succ_of_le hi⟩)
      (show TruncatedWittVector.truncate (Nat.succ_le_of_lt hr)
          (v + (p : TruncatedWittVector p n k) * w) =
          TruncatedWittVector.truncate (Nat.succ_le_of_lt hr) y by
        rw [map_add, hwd, ← map_add, add_sub_cancel])
    rwa [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate] at hc

private def IsCohenExpanded (B : Set k) (n : ℕ) (z : TruncatedWittVector p n k) : Prop :=
  ∃ (f : {e : B →₀ ℕ // ∀ b, e b < p ^ (n - 1)} →₀ powTruncSubring (p := p) n (n - 1))
    (y : TruncatedWittVector p n k),
    y ∈ cohenTruncSubring p B n ∧
      z = (f.sum fun e u ↦ u.val *
          (e.val.prod fun b m ↦ TruncatedWittVector.teichmuller (p := p) (n := n) (b : k) ^ m)) +
        (p : TruncatedWittVector p n k) * y

private theorem isCohenExpanded_of_mem {B : Set k} {n : ℕ} (hn : 2 ≤ n)
    {z : TruncatedWittVector p n k} (hz : z ∈ cohenTruncSubring p B n) :
    IsCohenExpanded B n z := by
  classical
  let teichProd : (B →₀ ℕ) → TruncatedWittVector p n k := fun e ↦
    e.prod fun b m ↦ TruncatedWittVector.teichmuller (p := p) (n := n) (b : k) ^ m
  let linSum : ({e : B →₀ ℕ // ∀ b, e b < p ^ (n - 1)} →₀ powTruncSubring (p := p) n (n - 1)) →
      TruncatedWittVector p n k := fun f ↦ f.sum fun e u ↦ u.val * teichProd e.val
  have hadd : ∀ {a b}, IsCohenExpanded B n a → IsCohenExpanded B n b →
      IsCohenExpanded B n (a + b) := by
    rintro a b ⟨fa, ya, hya, rfl⟩ ⟨fb, yb, hyb, rfl⟩
    refine ⟨fa + fb, ya + yb, add_mem hya hyb, ?_⟩; change _ = linSum (fa + fb) + _
    rw [show linSum (fa + fb) = linSum fa + linSum fb from
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ u₁ u₂ ↦ add_mul u₁.val u₂.val _)]
    dsimp only [linSum]; ring
  have hzero : IsCohenExpanded B n 0 := ⟨0, 0, zero_mem _, by simp⟩
  let e₀ : {e : B →₀ ℕ // ∀ b, e b < p ^ (n - 1)} := ⟨0, fun _ ↦ pow_pos hp.out.pos (n - 1)⟩
  let S : Subring (TruncatedWittVector p n k) :=
    { carrier := {w | IsCohenExpanded B n w}
      zero_mem' := hzero
      one_mem' := ⟨Finsupp.single e₀ 1, 0, zero_mem _, by simp [e₀]⟩
      add_mem' := fun ha hb ↦ hadd ha hb
      neg_mem' := by
        rintro _ ⟨f, y, hy, rfl⟩; refine ⟨-f, -y, neg_mem hy, ?_⟩
        rw [Finsupp.sum_neg_index (fun _ ↦ zero_mul _)]
        have hneg : (f.sum fun e u ↦ (-u).val * teichProd e.val) = -linSum f := by
          simp only [linSum, Finsupp.sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ neg_mul _ _
        change -(linSum f + _) = (f.sum fun e u ↦ (-u).val * teichProd e.val) + _; rw [hneg]; ring
      mul_mem' := by
        rintro z₁ z₂ ⟨f₁, y₁, hy₁, rfl⟩ ⟨f₂, y₂, hy₂, rfl⟩
        have hS : ∀ f, linSum f ∈ cohenTruncSubring p B n := fun f ↦ sum_mem fun e _ ↦ mul_mem
          (mem_cohenTruncSubring_of_forall_coeff_mem (mem_powTruncSubring_iff.mp (f e).property))
          (teichmuller_prod_mem_cohenTruncSubring e.val)
        suffices hSS : IsCohenExpanded B n (linSum f₁ * linSum f₂) by
          obtain ⟨f₃, y₃, hy₃, h₃⟩ := hSS
          exact ⟨f₃, y₃ + linSum f₁ * y₂ + y₁ * linSum f₂ +
              (p : TruncatedWittVector p n k) * y₁ * y₂,
            add_mem (add_mem (add_mem hy₃ (mul_mem (hS f₁) hy₂)) (mul_mem hy₁ (hS f₂)))
              (mul_mem (mul_mem (natCast_mem _ p) hy₁) hy₂),
            by change (linSum f₁ + _) * (linSum f₂ + _) = linSum f₃ + _; linear_combination h₃⟩
        dsimp only [linSum, Finsupp.sum]; rw [Finset.sum_mul]
        refine Finset.sum_induction _ (IsCohenExpanded B n) (fun _ _ ↦ hadd) hzero fun e₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_induction _ (IsCohenExpanded B n) (fun _ _ ↦ hadd) hzero fun e₂ _ ↦ ?_
        let esum := e₁.val + e₂.val
        let q := esum.mapRange (· / p ^ (n - 1)) (Nat.zero_div _)
        let rem := esum.mapRange (· % p ^ (n - 1)) (Nat.zero_mod _)
        have hrem_lt : ∀ b, rem b < p ^ (n - 1) := fun b ↦
          by rw [Finsupp.mapRange_apply]; exact Nat.mod_lt _ (pow_pos hp.out.pos (n - 1))
        have hsplit : teichProd e₁.val * teichProd e₂.val =
            TruncatedWittVector.teichmuller (p := p) (n := n)
              ((q.prod fun b m ↦ (b : k) ^ m) ^ p ^ (n - 1)) * teichProd rem := by
          dsimp only [teichProd]
          rw [← Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Field.finsuppProd_divMod_eq
              (fun x : B ↦ TruncatedWittVector.teichmuller (p := p) (n := n) (x : k))
              esum (p ^ (n - 1))]
          congr 1; rw [map_pow, map_finsuppProd]; simp only [map_pow]; rfl
        let uq : powTruncSubring (p := p) n (n - 1) :=
          ⟨TruncatedWittVector.teichmuller (p := p) (n := n)
            ((q.prod fun b m ↦ (b : k) ^ m) ^ p ^ (n - 1)),
           teichmuller_mem_powTruncSubring_of_mem (Field.pow_mem_powSubfield _ _)⟩
        refine ⟨Finsupp.single ⟨rem, hrem_lt⟩ (f₁ e₁ * f₂ e₂ * uq), 0, zero_mem _, ?_⟩
        rw [Finsupp.sum_single_index (zero_mul _), mul_zero, add_zero]
        change ((f₁ e₁).val * teichProd e₁.val) * ((f₂ e₂).val * teichProd e₂.val) =
          ((f₁ e₁).val * (f₂ e₂).val * uq.val) * teichProd rem
        rw [show ((f₁ e₁).val * teichProd e₁.val) * ((f₂ e₂).val * teichProd e₂.val) =
            (f₁ e₁).val * (f₂ e₂).val *
                (teichProd e₁.val * teichProd e₂.val) by ring, hsplit]; ring }
  refine (show cohenTruncSubring p B n ≤ S from ?_) hz
  rw [cohenTruncSubring_def, Subring.closure_le]; rintro x (hx | ⟨b, hb, rfl⟩)
  · exact ⟨Finsupp.single e₀ ⟨x, mem_powTruncSubring_iff.mpr hx⟩, 0, zero_mem _, by simp [e₀]⟩
  · let eb : {e : B →₀ ℕ // ∀ b, e b < p ^ (n - 1)} :=
      ⟨Finsupp.single ⟨b, hb⟩ 1, fun c ↦ by
        rcases eq_or_ne c ⟨b, hb⟩ with rfl | hc
        · rw [Finsupp.single_eq_same]; exact one_lt_pow₀ hp.out.one_lt (by omega)
        · rw [Finsupp.single_eq_of_ne hc]; exact pow_pos hp.out.pos (n - 1)⟩
    exact ⟨Finsupp.single eb 1, 0, zero_mem _, by simp [eb]⟩

/-- **Exact `p`-divisibility in `cohenTruncSubring`**: over a `p`-basis `B` of `k`, for `1 ≤ n`,
`x ∈ C_n(B)` with `x.coeff 0 = 0` iff `x = p * y` for some `y ∈ C_n(B)`. -/
theorem mem_cohenTruncSubring_and_coeff_zero_eq_zero_iff [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) {n : ℕ} [NeZero n] {x : TruncatedWittVector p n k} :
    (x ∈ cohenTruncSubring p B n ∧ x.coeff 0 = 0) ↔
      ∃ y ∈ cohenTruncSubring p B n, x = (p : TruncatedWittVector p n k) * y := by
  constructor
  · rintro ⟨hx, hx0⟩
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) with rfl | hn2
    · exact ⟨0, zero_mem _, TruncatedWittVector.ext fun i ↦ by
        rw [Fin.eq_zero i, hx0, mul_zero, TruncatedWittVector.coeff_zero]⟩
    · obtain ⟨f, y, hy, rfl⟩ := isCohenExpanded_of_mem hn2 hx
      dsimp only [Finsupp.sum] at hx0 ⊢
      have hc_sum : ∑ e ∈ f.support,
          (⟨(f e).val.coeff 0, (mem_powTruncSubring_iff.mp (f e).property) 0⟩ :
            Field.powSubfield k p (n - 1)) • (e.val.prod fun b m ↦ (b : k) ^ m) = 0 := by
        change ∑ e ∈ f.support, (f e).val.coeff 0 * (e.val.prod fun b m ↦ (b : k) ^ m) = 0
        rw [← TruncatedWittVector.constantCoeff_apply, map_add, map_sum,
          TruncatedWittVector.constantCoeff_apply (_ * y), mul_comm _ y,
          trunc_mul_p_coeff_zero, add_zero] at hx0
        simpa only [map_mul, TruncatedWittVector.constantCoeff_apply,
          teichmuller_prod_coeff_zero] using hx0
      have hf_div : ∀ e ∈ f.support, ∃ w ∈ cohenTruncSubring p B n,
          (f e).val = (p : TruncatedWittVector p n k) * w := fun e he ↦ by
        have hc0 : (f e).val.coeff 0 = 0 := congrArg Subtype.val
          (linearIndependent_iff'.mp (Field.IsPBasis.linearIndependent_pow hB (n - 1))
            f.support _ hc_sum e he)
        have hfe_pow : ∀ i : Fin n, (f e).val.coeff i ∈ Field.powSubfield k p ((n - 2) + 1) := by
          rw [show n - 2 + 1 = n - 1 by omega]; exact mem_powTruncSubring_iff.mp (f e).property
        obtain ⟨z, hz_pow, hzp⟩ := exists_mul_p_eq_of_coeff_zero_eq_zero hfe_pow hc0
        obtain ⟨w, hw_cohen, hw_eq⟩ :=
          exists_mem_cohenTruncSubring_coeff_eq hB (by omega : n - 2 < n) hz_pow
        refine ⟨w, hw_cohen, ?_⟩
        rw [← hzp, mul_comm _ z, mul_comm _ w]; ext ⟨i, hi⟩
        cases i with
        | zero =>
          change (z * _).coeff 0 = (w * _).coeff 0
          rw [trunc_mul_p_coeff_zero, trunc_mul_p_coeff_zero]
        | succ j =>
          rw [trunc_mul_p_coeff_succ z hi, trunc_mul_p_coeff_succ w hi,
            hw_eq ⟨j, Nat.lt_of_succ_lt hi⟩ (by simp; omega)]
      choose w hw_cohen hw_eq using hf_div
      refine ⟨(∑ e ∈ f.support.attach,
          w e.val e.property * (e.val.val.prod fun b m ↦
            TruncatedWittVector.teichmuller (p := p) (n := n) (b : k) ^ m)) + y,
        add_mem (sum_mem fun e _ ↦
          mul_mem (hw_cohen e.val e.property)
              (teichmuller_prod_mem_cohenTruncSubring e.val.val)) hy, ?_⟩
      rw [mul_add, Finset.mul_sum, ← Finset.sum_attach f.support]
      congr 1; exact Finset.sum_congr rfl fun e _ ↦ by rw [hw_eq e.val e.property, mul_assoc]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mul_mem (natCast_mem _ p) hy, by rw [mul_comm, trunc_mul_p_coeff_zero]⟩

/-- Truncation `W_m(k) → W_n(k)` (`n ≤ m`) maps `cohenTruncSubring p B m` into `C_n(B)`. -/
theorem truncate_mem_cohenTruncSubring {B : Set k} {n m : ℕ} (hnm : n ≤ m)
    {x : TruncatedWittVector p m k} (hx : x ∈ cohenTruncSubring p B m) :
    TruncatedWittVector.truncate hnm x ∈ cohenTruncSubring p B n := by
  change x ∈ (cohenTruncSubring p B n).comap (TruncatedWittVector.truncate hnm)
  refine (Subring.closure_le.mpr ?_) hx; rintro z (hz | ⟨b, hb, rfl⟩)
  · exact mem_cohenTruncSubring_of_forall_coeff_mem fun i ↦ by
      rw [TruncatedWittVector.coeff_truncate]
      exact Field.powSubfield_antitone (Nat.sub_le_sub_right hnm 1) (hz (Fin.castLE hnm i))
  · change TruncatedWittVector.truncate (p := p) hnm (TruncatedWittVector.teichmuller b) ∈
        cohenTruncSubring p B n
    rw [TruncatedWittVector.truncate_teichmuller]; exact teichmuller_mem_cohenTruncSubring hb

/-- **Surjectivity of truncated Cohen transitions**: over a `p`-basis `B` of `k`, for `1 ≤ n`,
`TruncatedWittVector.truncate (Nat.le_succ n)` maps `C_{n + 1}(B)` onto `C_n(B)`. -/
theorem cohenTruncSubring_truncate_surjective [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) {n : ℕ} (hn : 1 ≤ n)
    {x : TruncatedWittVector p n k} (hx : x ∈ cohenTruncSubring p B n) :
    ∃ y ∈ cohenTruncSubring p B (n + 1),
      TruncatedWittVector.truncate (Nat.le_succ n) y = x := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  suffices hle : cohenTruncSubring p B n ≤
      (cohenTruncSubring p B (n + 1)).map (TruncatedWittVector.truncate (Nat.le_succ n)) from hle hx
  rw [cohenTruncSubring_def, Subring.closure_le]; rintro z (hz | ⟨b, hb, rfl⟩)
  · let z' : TruncatedWittVector p (n + 1) k := TruncatedWittVector.mk p fun i ↦
      if hi : (i : ℕ) < n then z.coeff ⟨i, hi⟩ else 0
    have hz' : ∀ i : Fin (n + 1), z'.coeff i ∈ Field.powSubfield k p (n - 1) := fun i ↦ by
      rw [TruncatedWittVector.coeff_mk]; split_ifs with hi
      · exact hz ⟨i, hi⟩
      · exact zero_mem _
    obtain ⟨u, hu, hu_eq⟩ :=
      exists_mem_cohenTruncSubring_coeff_eq hB (Nat.sub_lt (Nat.succ_pos n) zero_lt_two) hz'
    refine ⟨u, hu, TruncatedWittVector.ext fun i ↦ ?_⟩
    rw [TruncatedWittVector.coeff_truncate, hu_eq (Fin.castLE (Nat.le_succ n) i) (by simp; omega)]
    simp [z', i.is_lt]
  · exact ⟨TruncatedWittVector.teichmuller b, teichmuller_mem_cohenTruncSubring hb,
      TruncatedWittVector.truncate_teichmuller (Nat.le_succ n) b⟩

variable (p) in
/-- The **Cohen subring** `C(B) ≤ WittVector p k` attached to `B : Set k`. -/
noncomputable def cohenSubring (B : Set k) : Subring (WittVector p k) where
  carrier := {x : WittVector p k | ∀ n : ℕ, 1 ≤ n → truncateFun n x ∈ cohenTruncSubring p B n}
  zero_mem' := fun n _ ↦ by rw [truncateFun_zero]; exact zero_mem _
  one_mem' := fun n _ ↦ by rw [truncateFun_one]; exact one_mem _
  add_mem' := fun hx hy n hn ↦ by rw [truncateFun_add]; exact add_mem (hx n hn) (hy n hn)
  neg_mem' := fun hx n hn ↦ by rw [truncateFun_neg]; exact neg_mem (hx n hn)
  mul_mem' := fun hx hy n hn ↦ by rw [truncateFun_mul]; exact mul_mem (hx n hn) (hy n hn)

theorem cohenSubring_def (B : Set k) :
    (cohenSubring p B : Set (WittVector p k)) =
      {x : WittVector p k | ∀ n : ℕ, 1 ≤ n → truncateFun n x ∈ cohenTruncSubring p B n} := rfl

@[simp, grind =]
theorem mem_cohenSubring_iff {B : Set k} {x : WittVector p k} :
    x ∈ cohenSubring p B ↔ ∀ n : ℕ, 1 ≤ n → truncateFun n x ∈ cohenTruncSubring p B n :=
  Iff.rfl

/-- The Cohen subring `cohenSubring p B` has characteristic zero. -/
instance charZero_cohenSubring (B : Set k) : CharZero (cohenSubring p B) :=
  charZero_of_inj_zero fun _ hm ↦ Nat.cast_eq_zero.mp (congrArg Subtype.val hm)

/-- **Exact `p`-divisibility in `cohenSubring`**: over a `p`-basis `B` of `k`, `x.1.coeff 0 = 0`
if and only if `(p : cohenSubring p B) ∣ x`. -/
theorem coeff_zero_eq_zero_iff_p_dvd_cohenSubring [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) (x : cohenSubring p B) :
    x.val.coeff 0 = 0 ↔ (p : cohenSubring p B) ∣ x := by
  constructor
  · intro hx0
    have hex : ∀ n : ℕ, ∃ y ∈ cohenTruncSubring p B (n + 1),
        truncate (n + 1) x.val = (p : TruncatedWittVector p (n + 1) k) * y := fun n ↦
      (mem_cohenTruncSubring_and_coeff_zero_eq_zero_iff hB).mp
        ⟨x.property (n + 1) (by omega), by rw [coeff_truncate, Fin.val_zero, hx0]⟩
    choose yn hyn_mem hyn_eq using hex
    have hyn_pow : ∀ (n j : ℕ) (hj : j < n),
        (yn n).coeff ⟨j, Nat.lt_succ_of_lt hj⟩ ^ p = x.val.coeff (j + 1) := fun n j hj ↦ by
      have hc := congrArg (TruncatedWittVector.coeff ⟨j + 1, Nat.succ_lt_succ hj⟩) (hyn_eq n)
      rw [coeff_truncate, mul_comm, trunc_mul_p_coeff_succ (yn n) (Nat.succ_lt_succ hj)] at hc
      exact hc.symm
    let y : WittVector p k := WittVector.mk p fun j ↦ (yn (j + 1)).coeff ⟨j, by omega⟩
    have hy_mem : y ∈ cohenSubring p B := fun n _ ↦ by
      have htrunc : truncateFun n y = TruncatedWittVector.truncate (Nat.le_succ n) (yn n) := by
        ext ⟨j, hj⟩; rw [coeff_truncateFun, WittVector.coeff_mk, TruncatedWittVector.coeff_truncate]
        exact (frobenius_inj k p) <|
          (hyn_pow (j + 1) j (Nat.lt_succ_self j)).trans (hyn_pow n j hj).symm
      rw [htrunc]; exact truncate_mem_cohenTruncSubring (Nat.le_succ n) (hyn_mem n)
    refine ⟨⟨y, hy_mem⟩, Subtype.ext ?_⟩
    change x.val = (p : WittVector p k) * y; rw [mul_comm]; ext (_ | j)
    · rw [hx0, mul_charP_coeff_zero]
    · rw [mul_charP_coeff_succ, WittVector.coeff_mk, hyn_pow (j + 1) j (Nat.lt_succ_self j)]
  · rintro ⟨y, rfl⟩
    change ((p : WittVector p k) * y.val).coeff 0 = 0; rw [mul_comm, mul_charP_coeff_zero]

/-- **Unit characterization in `cohenSubring`**: over a `p`-basis `B` of `k`, `x` is a unit in
`cohenSubring p B` if and only if `x.1.coeff 0 ≠ 0`. -/
theorem isUnit_iff_coeff_zero_ne_zero [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) (x : cohenSubring p B) :
    IsUnit x ↔ x.val.coeff 0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg (fun z : cohenSubring p B ↦ z.val.coeff 0) u.val_inv
    change (u.val.val * (↑u⁻¹ : cohenSubring p B).val).coeff 0 = (1 : WittVector p k).coeff 0 at h1
    rw [← constantCoeff_apply, map_mul, constantCoeff_apply, h0, zero_mul, one_coeff_zero] at h1
    exact zero_ne_one h1
  · intro hx0
    obtain ⟨u, hu⟩ := isUnit_of_coeff_zero_ne_zero x.val hx0
    have hu_inv : (↑u⁻¹ : WittVector p k) ∈ cohenSubring p B := fun n hn ↦ by
      have : NeZero n := ⟨by omega⟩
      let xn := truncate n x.val
      obtain ⟨v₀, hv₀_mem, hv₀_c0⟩ := exists_mem_cohenTruncSubring_coeff_eq hB
        (by omega : 0 < n) (y := TruncatedWittVector.teichmuller (x.val.coeff 0)⁻¹)
        (fun _ ↦ by rw [Field.powSubfield_zero]; trivial)
      let r := 1 - xn * v₀
      have hr_mem : r ∈ cohenTruncSubring p B n :=
          sub_mem (one_mem _) (mul_mem (x.property n hn) hv₀_mem)
      have hr0 : r.coeff 0 = 0 := by
        rw [← TruncatedWittVector.constantCoeff_apply, map_sub, map_one, map_mul,
          TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.constantCoeff_apply,
          hv₀_c0 0 le_rfl, TruncatedWittVector.coeff_teichmuller_zero,
          coeff_truncate, Fin.val_zero, mul_inv_cancel₀ hx0, sub_self]
      obtain ⟨t, _, hrt⟩ := (mem_cohenTruncSubring_and_coeff_zero_eq_zero_iff hB).mp ⟨hr_mem, hr0⟩
      have hr_nil : r ^ n = 0 := by
        have hp_nil : (p : TruncatedWittVector p n k) ^ n = 0 := by
          ext ⟨j, hj⟩; rw [← map_natCast (truncate n) p, ← map_pow, coeff_truncate,
            TruncatedWittVector.coeff_zero, Fin.val_mk, coeff_p_pow_eq_zero p k hj.ne]
        rw [hrt, mul_pow, hp_nil, zero_mul]
      let wn := v₀ * ∑ i ∈ Finset.range n, r ^ i
      have hxwn : xn * wn = 1 := by
        calc xn * wn = (1 - r) * ∑ i ∈ Finset.range n, r ^ i := by simp [wn, r, mul_assoc]
          _ = 1 - r ^ n := by simpa [sub_eq_neg_add] using mul_neg_geom_sum r n
          _ = 1 := by rw [hr_nil, sub_zero]
      have hxu : xn * truncate n (↑u⁻¹ : WittVector p k) = 1 := by
        dsimp only [xn]; rw [← map_mul, ← hu, Units.mul_inv, map_one]
      have heq : truncateFun n (↑u⁻¹ : WittVector p k) = wn := by
        change truncate n (↑u⁻¹ : WittVector p k) = wn
        calc truncate n (↑u⁻¹ : WittVector p k)
            = (wn * xn) * truncate n (↑u⁻¹ : WittVector p k) := by rw [mul_comm wn, hxwn, one_mul]
          _ = wn := by rw [mul_assoc, hxu, mul_one]
      rw [heq]; exact mul_mem hv₀_mem (sum_mem fun i _ ↦ pow_mem hr_mem i)
    exact ⟨⟨x, ⟨↑u⁻¹, hu_inv⟩,
      Subtype.ext (by change x.val * ↑u⁻¹ = 1; rw [← hu, Units.mul_inv]),
      Subtype.ext (by change ↑u⁻¹ * x.val = 1; rw [← hu, Units.inv_mul])⟩, rfl⟩

private theorem pow_p_dvd_cohenSubring_iff [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) (m : ℕ) (x : cohenSubring p B) :
    (p : cohenSubring p B) ^ m ∣ x ↔ ∀ i < m, x.val.coeff i = 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    constructor
    · rintro ⟨y, rfl⟩ i hi
      change ((p : WittVector p k) ^ (m + 1) * y.val).coeff i = 0
      rw [pow_succ', mul_assoc, mul_comm (p : WittVector p k)]
      cases i with
      | zero => exact mul_charP_coeff_zero _
      | succ j =>
        have hj : ((p : WittVector p k) ^ m * y.val).coeff j = 0 :=
          (ih ((p : cohenSubring p B) ^ m * y)).mp ⟨y, rfl⟩ j (Nat.lt_of_succ_lt_succ hi)
        rw [mul_charP_coeff_succ, hj, zero_pow hp.out.ne_zero]
    · intro h
      obtain ⟨y, rfl⟩ :=
        (coeff_zero_eq_zero_iff_p_dvd_cohenSubring hB x).mp (h 0 (Nat.zero_lt_succ m))
      obtain ⟨z, rfl⟩ := (ih y).mpr fun j hj ↦ (frobenius_inj k p) <| by
        rw [frobenius_def, map_zero, ← mul_charP_coeff_succ y.val j, mul_comm]
        exact h (j + 1) (Nat.succ_lt_succ hj)
      exact ⟨z, by rw [pow_succ', mul_assoc]⟩

/-- Over a `p`-basis `B` of `k`, `(p : cohenSubring p B)` is irreducible in `cohenSubring p B`. -/
theorem irreducible_p_cohenSubring [ExpChar k p] {B : Set k} (hB : PaperLib.Field.IsPBasis k p B) :
    Irreducible (p : cohenSubring p B) := by
  refine ⟨by rw [isUnit_iff_coeff_zero_ne_zero hB]; exact not_not.mpr (coeff_p_zero p k),
    fun a b hab ↦ ?_⟩
  by_cases ha0 : a.val.coeff 0 = 0
  · obtain ⟨a', rfl⟩ := (coeff_zero_eq_zero_iff_p_dvd_cohenSubring hB a).mp ha0
    have hp_ne : (p : cohenSubring p B) ≠ 0 :=
      fun h ↦ WittVector.p_ne_zero p k (congrArg Subtype.val h)
    have h1 : b * a' = 1 := mul_left_cancel₀ hp_ne (by linear_combination hab.symm)
    exact Or.inr ⟨⟨b, a', h1, mul_comm b a' ▸ h1⟩, rfl⟩
  · exact Or.inl ((isUnit_iff_coeff_zero_ne_zero hB a).mpr ha0)

/-- **Cohen's DVR theorem**: over a `p`-basis `B` of `k`, `cohenSubring p B` is a discrete
valuation ring with uniformizer `p`. -/
theorem isDiscreteValuationRing_cohenSubring [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) :
    IsDiscreteValuationRing (cohenSubring p B) := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨(p : cohenSubring p B), irreducible_p_cohenSubring hB, fun {x} hx ↦ ?_⟩; classical
  have hex : ∃ m : ℕ, x.val.coeff m ≠ 0 := by
    by_contra! hall
    exact hx (Subtype.ext (WittVector.ext fun m ↦ (hall m).trans (zero_coeff p k m).symm))
  let m := Nat.find hex
  obtain ⟨u, hxu⟩ := (pow_p_dvd_cohenSubring_iff hB m x).mpr
    fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have hu0 : u.val.coeff 0 ≠ 0 := fun hu0 ↦ by
    obtain ⟨v, rfl⟩ := (coeff_zero_eq_zero_iff_p_dvd_cohenSubring hB u).mp hu0
    exact Nat.find_spec hex ((pow_p_dvd_cohenSubring_iff hB (m + 1) x).mp
      ⟨v, by rw [hxu, pow_succ, mul_assoc]⟩ m (Nat.lt_succ_self m))
  obtain ⟨u_unit, rfl⟩ := (isUnit_iff_coeff_zero_ne_zero hB u).mpr hu0
  exact ⟨m, u_unit, hxu.symm⟩

/-- Surjectivity of `WittVector.constantCoeff` restricted to `cohenSubring p B`. -/
theorem constantCoeff_cohenSubring_surjective [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) :
    Function.Surjective
      ((constantCoeff : WittVector p k →+* k).comp (cohenSubring p B).subtype) := by
  intro a
  let step : ∀ n : ℕ, {z : TruncatedWittVector p (n + 1) k // z ∈ cohenTruncSubring p B (n + 1)} :=
    Nat.rec ⟨TruncatedWittVector.teichmuller a, by rw [cohenTruncSubring_one_eq_top]; trivial⟩
      fun n prev ↦
        let hsurj := cohenTruncSubring_truncate_surjective hB (Nat.succ_pos n) prev.property
        ⟨hsurj.choose, hsurj.choose_spec.1⟩
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      TruncatedWittVector.truncate (Nat.add_le_add_right hmn 1) (step n).val = (step m).val := by
    intro m n hmn; induction hmn with
    | refl => ext i; rw [TruncatedWittVector.coeff_truncate]; rfl
    | @step r hmr ih =>
      have hs := (cohenTruncSubring_truncate_surjective hB (Nat.succ_pos r)
          (step r).property).choose_spec
      rw [← ih, ← hs.2, ← RingHom.comp_apply,
        TruncatedWittVector.truncate_comp (Nat.add_le_add_right hmr 1) (Nat.le_succ (r + 1))]
  let w : WittVector p k := WittVector.mk p fun i ↦ (step i).val.coeff ⟨i, Nat.lt_succ_self i⟩
  have hw_trunc : ∀ n : ℕ, truncateFun (n + 1) w = (step n).val := fun n ↦ by
    ext ⟨i, hi⟩; rw [coeff_truncateFun, WittVector.coeff_mk, ← hcompat (Nat.le_of_lt_succ hi),
      TruncatedWittVector.coeff_truncate]; rfl
  have hw_mem : w ∈ cohenSubring p B := fun n hn ↦ by
    rcases n with _ | n; · omega
    rw [hw_trunc n]; exact (step n).property
  refine ⟨⟨w, hw_mem⟩, ?_⟩; change w.coeff 0 = a
  have h0 : (truncateFun 1 w).coeff 0 =
      (TruncatedWittVector.teichmuller (p := p) (n := 1) a).coeff 0 :=
    congrArg (TruncatedWittVector.coeff 0) (hw_trunc 0)
  rwa [coeff_truncateFun, Fin.val_zero, TruncatedWittVector.coeff_teichmuller_zero] at h0

/-- **Residue field isomorphism of the Cohen ring**:
`IsLocalRing.ResidueField (cohenSubring p B) ≃+* k`. -/
noncomputable def cohenResidueEquiv [ExpChar k p] {B : Set k}
    (hB : PaperLib.Field.IsPBasis k p B) :
    let _ : IsDiscreteValuationRing (cohenSubring p B) := isDiscreteValuationRing_cohenSubring hB
    IsLocalRing.ResidueField (cohenSubring p B) ≃+* k := by
  let _ : IsDiscreteValuationRing (cohenSubring p B) := isDiscreteValuationRing_cohenSubring hB
  let f : cohenSubring p B →+* k :=
    (constantCoeff : WittVector p k →+* k).comp (cohenSubring p B).subtype
  have hker : IsLocalRing.maximalIdeal (cohenSubring p B) = RingHom.ker f := by
    rw [(irreducible_p_cohenSubring hB).maximalIdeal_eq]; ext x
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    exact (coeff_zero_eq_zero_iff_p_dvd_cohenSubring hB x).symm
  exact (Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective (constantCoeff_cohenSubring_surjective hB))

@[simp]
theorem cohenResidueEquiv_residue [ExpChar k p] {B : Set k} (hB : PaperLib.Field.IsPBasis k p B)
    (x : cohenSubring p B) :
    let _ : IsDiscreteValuationRing (cohenSubring p B) := isDiscreteValuationRing_cohenSubring hB
    cohenResidueEquiv hB (IsLocalRing.residue (cohenSubring p B) x) = x.val.coeff 0 := rfl

/-- **`p`-adic completeness of the Cohen ring**: `cohenSubring p B` is complete for `(p)`. -/
theorem isAdicComplete_cohenSubring [ExpChar k p] {B : Set k} (hB : PaperLib.Field.IsPBasis k p B) :
    let _ : IsDiscreteValuationRing (cohenSubring p B) := isDiscreteValuationRing_cohenSubring hB
    IsAdicComplete (IsLocalRing.maximalIdeal (cohenSubring p B)) (cohenSubring p B) := by
  let _ : IsDiscreteValuationRing (cohenSubring p B) := isDiscreteValuationRing_cohenSubring hB
  have hmem_pow : ∀ (n : ℕ) (z : cohenSubring p B),
      z ∈ IsLocalRing.maximalIdeal (cohenSubring p B) ^ n • (⊤ : Submodule (cohenSubring p B) _) ↔
        ∀ i < n, z.val.coeff i = 0 := fun n z ↦ by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, (irreducible_p_cohenSubring hB).maximalIdeal_eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact pow_p_dvd_cohenSubring_iff hB n z
  rw [isAdicComplete_iff]
  refine ⟨⟨fun x hx ↦ Subtype.ext (WittVector.ext fun i ↦ ?_)⟩, ⟨fun f hf ↦ ?_⟩⟩
  · exact ((hmem_pow (i + 1) x).mp (by simpa only [sub_zero] using SModEq.sub_mem.mp (hx (i + 1)))
      i (Nat.lt_succ_self i)).trans (zero_coeff p k i).symm
  · have hstab : ∀ {m n : ℕ}, m ≤ n → ∀ i < m, (f m).val.coeff i = (f n).val.coeff i := by
      intro m n hmn i hi
      have hsub := (hmem_pow m (f m - f n)).mp (SModEq.sub_mem.mp (hf hmn))
      have htr : truncate m (f m).val = truncate m (f n).val := sub_eq_zero.mp <| by
        rw [← map_sub, show (f m).val - (f n).val = (f m - f n).val from rfl]; ext ⟨j, hj⟩
        rw [coeff_truncate, TruncatedWittVector.coeff_zero, hsub j hj]
      simpa only [coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) htr
    let w : WittVector p k := WittVector.mk p fun i ↦ (f (i + 1)).val.coeff i
    have hw_trunc : ∀ n : ℕ, truncateFun n w = truncateFun n (f n).val := fun n ↦ by
      ext ⟨i, hi⟩; rw [coeff_truncateFun, coeff_truncateFun, WittVector.coeff_mk]
      exact hstab (Nat.succ_le_of_lt hi) i (Nat.lt_succ_self i)
    let wc : cohenSubring p B := ⟨w, fun n hn ↦ by rw [hw_trunc n]; exact (f n).property n hn⟩
    refine ⟨wc, fun n ↦ SModEq.sub_mem.mpr ((hmem_pow n (f n - wc)).mpr fun i hi ↦ ?_)⟩
    have htr : truncate n (f n - wc).val = 0 := by
      rw [show (f n - wc).val = (f n).val - w from rfl, map_sub]
      exact sub_eq_zero.mpr (hw_trunc n).symm
    simpa only [coeff_truncate, TruncatedWittVector.coeff_zero] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) htr

end CohenRing

end WittVector

namespace Field

open PaperLib.Field hiding exists_isPBasis

/-- **Uniform existence of a complete characteristic-zero DVR with given residue field**: every
field `k : Type u` is isomorphic to the residue field of a complete characteristic-zero DVR. -/
theorem exists_complete_dvr_charZero (k : Type u) [Field k] :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : CharZero C)
      (_ : IsDiscreteValuationRing C) (_ : IsAdicComplete (IsLocalRing.maximalIdeal C) C),
      Nonempty (IsLocalRing.ResidueField C ≃+* k) := by
  have : CharP k (ringChar k) := ringChar.charP k
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hprime | hzero
  · have : Fact (ringChar k).Prime := ⟨hprime⟩
    have : ExpChar k (ringChar k) := ExpChar.prime hprime
    obtain ⟨B, hB⟩ := exists_isPBasis k (ringChar k)
    let C := WittVector.cohenSubring (ringChar k) B
    let hDVR : IsDiscreteValuationRing C := WittVector.isDiscreteValuationRing_cohenSubring hB
    exact ⟨C, inferInstance, inferInstance, inferInstance, hDVR,
      WittVector.isAdicComplete_cohenSubring hB, ⟨WittVector.cohenResidueEquiv hB⟩⟩
  · have : CharP k 0 := ringChar.of_eq hzero
    have : CharZero k := CharP.charP_to_charZero k
    have : CharZero (PowerSeries k) :=
      charZero_of_injective_ringHom (PowerSeries.C_injective (R := k))
    have hcomp : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) := by
      rw [PowerSeries.maximalIdeal_eq_span_X]; exact inferInstance
    exact ⟨PowerSeries k, inferInstance, inferInstance, inferInstance, inferInstance, hcomp,
      ⟨PowerSeries.residueFieldOfPowerSeries⟩⟩

end Field

namespace IsDiscreteValuationRing

section Cardinality

variable (C : Type u) [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [IsAdicComplete (IsLocalRing.maximalIdeal C) C]

/-- Noncanonical digit-expansion bijection `(ℕ → IsLocalRing.ResidueField C) ≃ C` for any complete
discrete valuation ring `C`. -/
noncomputable def digitEquiv : (ℕ → IsLocalRing.ResidueField C) ≃ C := by
  classical
  let π : C := (exists_irreducible C).choose
  have hπ : Irreducible π := (exists_irreducible C).choose_spec
  have hmax : IsLocalRing.maximalIdeal C = Ideal.span {π} := hπ.maximalIdeal_eq
  let rep : IsLocalRing.ResidueField C → C := fun r ↦
    if r = 0 then 0 else (IsLocalRing.residue_surjective r).choose
  have hrep_res : ∀ r, IsLocalRing.residue C (rep r) = r := fun r ↦ by
    dsimp only [rep]; split_ifs with hr; · rw [hr, map_zero]
    · exact (IsLocalRing.residue_surjective r).choose_spec
  have hmem_pow : ∀ (n : ℕ) (z : C),
      z ∈ IsLocalRing.maximalIdeal C ^ n • (⊤ : Submodule C C) ↔ π ^ n ∣ z := fun n z ↦ by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, hmax, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton
  let partSum : (ℕ → IsLocalRing.ResidueField C) → ℕ → C := fun d n ↦
    ∑ i ∈ Finset.range n, rep (d i) * π ^ i
  have hcauchy : ∀ (d : ℕ → IsLocalRing.ResidueField C) {m n : ℕ}, m ≤ n →
      partSum d m ≡ partSum d n [SMOD (IsLocalRing.maximalIdeal C) ^ m • (⊤ : Submodule C C)] := by
    intro d m n hmn; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    refine SModEq.sub_mem.mpr ((hmem_pow m _).mpr ?_)
    dsimp only [partSum]; rw [Finset.sum_range_add, sub_add_cancel_left, dvd_neg]
    exact Finset.dvd_sum fun j _ ↦ ⟨rep (d (m + j)) * π ^ j, by rw [pow_add]; ring⟩
  let limMap : (ℕ → IsLocalRing.ResidueField C) → C := fun d ↦
    (IsPrecomplete.prec (I := IsLocalRing.maximalIdeal C) inferInstance
      (f := fun n ↦ partSum d n) (fun hmn ↦ hcauchy d hmn)).choose
  have hlim : ∀ (d : ℕ → IsLocalRing.ResidueField C) (n : ℕ),
      partSum d n ≡ limMap d [SMOD (IsLocalRing.maximalIdeal C) ^ n • (⊤ : Submodule C C)] :=
    fun d ↦ (IsPrecomplete.prec (I := IsLocalRing.maximalIdeal C) inferInstance
      (f := fun n ↦ partSum d n) (fun hmn ↦ hcauchy d hmn)).choose_spec
  refine Equiv.ofBijective limMap ⟨fun d₁ d₂ heq ↦ ?_, fun c ↦ ?_⟩
  · by_contra hne
    have hex : ∃ m : ℕ, d₁ m ≠ d₂ m := Function.ne_iff.mp hne
    let m := Nat.find hex
    have hdvd : π ^ (m + 1) ∣ partSum d₁ (m + 1) - partSum d₂ (m + 1) :=
      (hmem_pow (m + 1) _).mp (SModEq.sub_mem.mp
        ((hlim d₁ (m + 1)).trans (heq ▸ (hlim d₂ (m + 1)).symm)))
    have hsum_eq : (∑ i ∈ Finset.range m, rep (d₁ i) * π ^ i) =
        ∑ i ∈ Finset.range m, rep (d₂ i) * π ^ i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [not_not.mp (Nat.find_min hex (Finset.mem_range.mp hi))]
    have hdiff : partSum d₁ (m + 1) - partSum d₂ (m + 1) = (rep (d₁ m) - rep (d₂ m)) * π ^ m := by
      dsimp only [partSum]; rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq]; ring
    rw [hdiff, pow_succ', mul_comm π (π ^ m)] at hdvd; obtain ⟨q, hq⟩ := hdvd
    have hker : rep (d₁ m) - rep (d₂ m) ∈ RingHom.ker (IsLocalRing.residue C) := by
      rw [IsLocalRing.ker_residue, hmax, Ideal.mem_span_singleton]
      exact ⟨q, mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) (by linear_combination hq)⟩
    rw [RingHom.mem_ker, map_sub, hrep_res, hrep_res, sub_eq_zero] at hker
    exact Nat.find_spec hex hker
  · have hdiv : ∀ x : C, ∃ y : C, x - rep (IsLocalRing.residue C x) = π * y := fun x ↦ by
      change π ∣ x - rep (IsLocalRing.residue C x)
      rw [← Ideal.mem_span_singleton, ← hmax, ← IsLocalRing.ker_residue, RingHom.mem_ker,
        map_sub, hrep_res, sub_self]
    let remSeq : ℕ → C := Nat.rec c fun _ prev ↦ (hdiv prev).choose
    let d : ℕ → IsLocalRing.ResidueField C := fun i ↦ IsLocalRing.residue C (remSeq i)
    have hrem : ∀ n : ℕ, c - partSum d n = π ^ n * remSeq n := fun n ↦ by
      induction n with
      | zero => simp [partSum, remSeq]
      | succ n ih =>
        have hstep : remSeq n - rep (d n) = π * remSeq (n + 1) := (hdiv (remSeq n)).choose_spec
        dsimp only [partSum]; rw [Finset.sum_range_succ]
        calc c - ((∑ x ∈ Finset.range n, rep (d x) * π ^ x) + rep (d n) * π ^ n)
            = π ^ n * (remSeq n - rep (d n)) := by rw [sub_add_eq_sub_sub, ih]; ring
          _ = π ^ (n + 1) * remSeq (n + 1) := by rw [hstep, pow_succ]; ring
    refine ⟨d, sub_eq_zero.mp (IsHausdorff.haus (I := IsLocalRing.maximalIdeal C) inferInstance
      (limMap d - c) fun n ↦ SModEq.sub_mem.mpr ?_)⟩
    rw [sub_zero, hmem_pow,
      show limMap d - c = -((partSum d n - limMap d) + (c - partSum d n)) by ring, dvd_neg]
    exact dvd_add ((hmem_pow n _).mp (SModEq.sub_mem.mp (hlim d n))) ⟨remSeq n, hrem n⟩

/-- **Cardinality of a complete DVR**: `#C = #(IsLocalRing.ResidueField C) ^ ℵ₀`. -/
theorem card_eq_card_residueField_pow_aleph0 :
    Cardinal.mk C = (Cardinal.mk (IsLocalRing.ResidueField C)) ^ Cardinal.aleph0 := by
  rw [← Cardinal.mk_congr (digitEquiv C), Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.lift_uzero]

variable {C} in
/-- **Cardinality of a valuation ball in a complete DVR**: for `Irreducible π`, `a : C`,
and `r : ℕ`, `#{x : C | ∃ c : C, x = a + π ^ r * c} = #(IsLocalRing.ResidueField C) ^ ℵ₀`. -/
theorem card_coset_pow_eq {π : C} (hπ : Irreducible π) (a : C) (r : ℕ) :
    Cardinal.mk {x : C | ∃ c : C, x = a + π ^ r * c} =
      (Cardinal.mk (IsLocalRing.ResidueField C)) ^ Cardinal.aleph0 := by
  have hbij : Function.Bijective
      (fun c : C ↦ (⟨a + π ^ r * c, c, rfl⟩ : {x : C | ∃ c : C, x = a + π ^ r * c})) :=
    ⟨fun c₁ c₂ h ↦ mul_left_cancel₀ (pow_ne_zero r hπ.ne_zero)
      (add_left_cancel (congrArg Subtype.val h)),
     fun ⟨_, c, hx⟩ ↦ ⟨c, Subtype.ext hx.symm⟩⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective _ hbij), card_eq_card_residueField_pow_aleph0 C]

end Cardinality

end IsDiscreteValuationRing

module

public import PaperLib.Logic.Temporal.Operations
import PaperLib.Logic.Temporal.NormalForms
import PaperLib.Logic.Temporal.CameronPermutations
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Endomorphism Classification for Temporal Structures

This module establishes Cameron's classification of first-order reducts of $(\mathbb{Q}; <)$ at
the level of temporal endomorphisms and primitive positive definability (Bodirsky and Kára 2009,
Theorem 20), proved unconditionally under standard Lean axioms:

1. **Signature-free Bodirsky–Nešetřil for temporal structures**
   (`isPPDefinable_iff_forall_polymorphism_of_temporal`): because every temporal relation of arity
   $k$ is determined by its weak-order profile subset, any temporal structure $(L, \mathbb{Q})$
   (even over an uncountable signature $L$) has the same polymorphisms and primitively positively
   definable relations as a countable-signature quotient, removing the signature-countability
   hypothesis from `bodirsky_nesetril_iff`.
2. **Unary diagonal definability criterion**: if every endomorphism of $(L, \mathbb{Q})$ preserves
   a relation $R$ and $\mathrm{Aut}(L, \mathbb{Q})$ acts transitively on $R$, then $R$ is
   primitively positively definable in $(L, \mathbb{Q})$.
3. **Endomorphism classification** (`temporal_endomorphism_classification`): every temporal
   structure $(L, \mathbb{Q})$ either admits a constant endomorphism, primitively positively
   defines one of $<$, $\mathrm{Cycl}$, $\mathrm{Betw}$, $\mathrm{Sep}$, or is preserved by all
   permutations of $\mathbb{Q}$.

## Main results

* `PaperLib.Temporal.isPPDefinable_iff_forall_polymorphism_of_temporal`: Bodirsky–Nešetřil
  characterization for arbitrary-signature temporal structures.
* `PaperLib.Temporal.temporal_endomorphism_classification`: Bodirsky–Kára Theorem 20 (Cameron's
  classification of temporal reducts).

## References

* P. J. Cameron, "Transitivity of permutation groups on unordered sets", *Mathematische
  Zeitschrift* 148:127–139, 1976, doi:10.1007/BF01214702.
* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010, Theorem 20, doi:10.1145/1667053.1667058.
-/

public section

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language PaperLib.ModelTheory PaperLib.UniversalAlgebra

universe u v

section CountableQuotient

private abbrev ProfileSet (k : ℕ) := Finset (Fin k → Fin k → Bool)

private def tupleProfile {k : ℕ} (x : Fin k → ℚ) : Fin k → Fin k → Bool :=
  fun i j => decide (x i ≤ x j)

private def TemporalQuotLang (L : Language.{u, v}) [L.Structure ℚ] :
    Language.{0, 0} where
  Functions _ := Empty
  Relations k := {S : ProfileSet k // ∃ r : L.Relations k,
    ∀ x : Fin k → ℚ, Structure.RelMap r x ↔ tupleProfile x ∈ S}

private instance (L : Language.{u, v}) [L.Structure ℚ] :
    (TemporalQuotLang L).IsRelational := fun _ => Empty.instIsEmpty

@[instance_reducible]
private def temporalQuotStructure (L : Language.{u, v}) [L.Structure ℚ] :
    (TemporalQuotLang L).Structure ℚ where
  funMap f := isEmptyElim f
  RelMap S x := tupleProfile x ∈ S.val

private theorem isTemporalStructure_temporalQuot (L : Language.{u, v}) [L.Structure ℚ] :
    @IsTemporalStructure (TemporalQuotLang L) inferInstance (temporalQuotStructure L) := by
  let _ := temporalQuotStructure L
  refine ⟨fun {k} S => ?_⟩
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab ha
  have hprof : tupleProfile a = tupleProfile b := by ext i j; simp [tupleProfile, hab i j]
  change tupleProfile b ∈ S.val
  rwa [← hprof]

private theorem rel_has_profileSet (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L] {k : ℕ} (r : L.Relations k) :
    ∃ S : ProfileSet k, ∀ x : Fin k → ℚ, Structure.RelMap r x ↔ tupleProfile x ∈ S := by
  classical
  refine ⟨Finset.univ.filter fun p : Fin k → Fin k → Bool =>
    ∃ y : Fin k → ℚ, Structure.RelMap r y ∧ tupleProfile y = p, fun x => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hprof⟩
    have hord : SameOrderProfile y x := fun i j => by
      simpa [tupleProfile] using congrFun (congrFun hprof i) j
    exact ((isTemporalRelation_iff_orderInvariant _).mp (htemp.definable_rel r)) hord hy

private theorem isStructurePolymorphism_quot_iff (L : Language.{u, v}) [L.IsRelational]
    [L.Structure ℚ] [IsTemporalStructure L] {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    @IsStructurePolymorphism (TemporalQuotLang L) ℚ (temporalQuotStructure L) m f ↔
      IsStructurePolymorphism L f := by
  let _ := temporalQuotStructure L
  rw [isStructurePolymorphism_iff_forall_rel, isStructurePolymorphism_iff_forall_rel]
  constructor
  · intro h k r
    obtain ⟨S, hS⟩ := rel_has_profileSet L r
    intro rows hrows
    exact (hS _).mpr (h ⟨S, r, hS⟩ rows fun j => (hS (rows j)).mp (hrows j))
  · intro h k S
    obtain ⟨r, hr⟩ := S.property
    intro rows hrows
    exact (hr _).mp (h r rows fun j => (hr (rows j)).mpr (hrows j))

private noncomputable def liftPPAtomFromQuot (L : Language.{u, v}) [L.Structure ℚ] {V : Type*} :
    PPAtom (TemporalQuotLang L) V → PPAtom L V
  | .falsum => .falsum
  | .varEq x y => .varEq x y
  | .rel S xs => .rel S.property.choose xs

private theorem realize_liftPPAtomFromQuot (L : Language.{u, v}) [L.Structure ℚ]
    {V : Type*} (a : PPAtom (TemporalQuotLang L) V) (v : V → ℚ) :
    (liftPPAtomFromQuot L a).Realize ℚ v ↔
      @PPAtom.Realize (TemporalQuotLang L) ℚ (temporalQuotStructure L) V a v := by
  cases a with
  | falsum => rfl
  | varEq _ _ => rfl
  | rel S xs => exact S.property.choose_spec (v ∘ xs)

/-- **Signature-free Bodirsky–Nešetřil theorem for temporal structures.** Over any relational
temporal structure `(L, ℚ)` (without assuming `L` is countable), a finitary relation is
primitively positively definable if and only if it is preserved by all finitary polymorphisms of
arity `m ≥ 1`. -/
theorem isPPDefinable_iff_forall_polymorphism_of_temporal (L : Language.{u, v}) [L.IsRelational]
    [L.Structure ℚ] [IsTemporalStructure L] {k : ℕ} (R : Set (Fin k → ℚ)) :
    IsPPDefinable L ℚ R ↔
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ f : (Fin m → ℚ) → ℚ,
        IsStructurePolymorphism L f → IsPolymorphism f R := by
  refine ⟨fun hR m hm f hf => hR.isPolymorphism hm hf, fun hpres => ?_⟩
  let _ := temporalQuotStructure L
  let _ := isTemporalStructure_temporalQuot L
  let _ : ∀ l : ℕ, Finite ((TemporalQuotLang L).Relations l) := fun _ =>
    Finite.of_injective Subtype.val Subtype.val_injective
  let _ : ∀ l : ℕ, Countable ((TemporalQuotLang L).Relations l) := fun _ => Finite.to_countable
  let _ : Countable (Σ l, (TemporalQuotLang L).Relations l) := inferInstance
  have hcat := IsTemporalStructure.isOmegaCategorical (TemporalQuotLang L)
  have hpp_q : @IsPPDefinable (TemporalQuotLang L) ℚ (temporalQuotStructure L) (Fin k) R :=
    (@bodirsky_nesetril_iff (TemporalQuotLang L) inferInstance inferInstance ℚ
      (temporalQuotStructure L) hcat k R).mpr fun m hm f hf =>
        hpres hm f ((isStructurePolymorphism_quot_iff L f).mp hf)
  obtain ⟨φ, hφ⟩ := hpp_q
  refine ⟨⟨φ.numQuant, φ.atoms.map (liftPPAtomFromQuot L)⟩, ?_⟩
  rw [hφ]; ext v
  simp only [Set.mem_ofPred_eq, PPFormula.realize_iff]
  refine exists_congr fun u => ⟨fun h a' ha' => ?_, fun h a ha => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    exact (realize_liftPPAtomFromQuot L a _).mpr (h a ha)
  · exact (realize_liftPPAtomFromQuot L a _).mp (h _ (List.mem_map_of_mem ha))

end CountableQuotient

section EndomorphismBasics

private def IsEnd (L : Language.{u, v}) [L.Structure ℚ] (e : ℚ → ℚ) : Prop :=
  IsStructurePolymorphism L (fun a : Fin 1 → ℚ => e (a 0))

private theorem isEnd_iff (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ] (e : ℚ → ℚ) :
    IsEnd L e ↔ ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → ℚ),
      Structure.RelMap r x → Structure.RelMap r (e ∘ x) := by
  rw [IsEnd, isStructurePolymorphism_iff_forall_rel]
  exact ⟨fun h _ r x hx => h r (fun _ => x) (fun _ => hx),
    fun h _ r rows hrows => h r (rows 0) (hrows 0)⟩

private theorem isEnd_comp {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    {e₁ e₂ : ℚ → ℚ} (h₁ : IsEnd L e₁) (h₂ : IsEnd L e₂) : IsEnd L (e₁ ∘ e₂) :=
  (isEnd_iff L _).mpr fun r x hx =>
    (isEnd_iff L e₁).mp h₁ r (e₂ ∘ x) ((isEnd_iff L e₂).mp h₂ r x hx)

private theorem isEnd_orderIso (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L] (α : ℚ ≃o ℚ) : IsEnd L α :=
  (isEnd_iff L α).mpr fun r _ hx => (htemp.definable_rel r).map_orderIso α hx

private def equivOfOrderIso (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L] (α : ℚ ≃o ℚ) : ℚ ≃[L] ℚ where
  toEquiv := α.toEquiv
  map_fun' f := isEmptyElim f
  map_rel' r x := by
    constructor
    · intro h
      have h' := (htemp.definable_rel r).map_orderIso α.symm h
      have heq : (⇑α.symm ∘ ⇑α ∘ x) = x := funext fun i => α.symm_apply_apply (x i)
      exact heq ▸ h'
    · intro h; exact (htemp.definable_rel r).map_orderIso α h

private def equivOfInvolutionEnd (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    (g : ℚ → ℚ) (hinv : ∀ x, g (g x) = x) (hend : IsEnd L g) : ℚ ≃[L] ℚ where
  toEquiv := Equiv.mk g g hinv hinv
  map_fun' f := isEmptyElim f
  map_rel' r x := by
    constructor
    · intro h
      have h' := (isEnd_iff L g).mp hend r (g ∘ x) h
      have heq : g ∘ g ∘ x = x := funext fun i => hinv (x i)
      exact heq ▸ h'
    · intro h; exact (isEnd_iff L g).mp hend r x h

private theorem isEnd_of_local_profile {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L] (g : ℚ → ℚ)
    (hloc : ∀ (k : ℕ) (x : Fin k → ℚ), ∃ e : ℚ → ℚ, IsEnd L e ∧
      SameOrderProfile (e ∘ x) (g ∘ x)) :
    IsEnd L g := by
  rw [isEnd_iff]
  intro k r x hx
  obtain ⟨e, he, hprof⟩ := hloc k x
  exact ((isTemporalRelation_iff_orderInvariant _).mp (htemp.definable_rel r)) hprof
    ((isEnd_iff L e).mp he r x hx)

private theorem hasConstantEndomorphism_of_not_injective_end {L : Language.{u, v}}
    [L.IsRelational] [L.Structure ℚ] [htemp : IsTemporalStructure L]
    {e : ℚ → ℚ} (he : IsEnd L e) (hni : ¬Function.Injective e) :
    HasConstantEndomorphism L ℚ := by
  classical
  have hex : ∃ a b : ℚ, a < b ∧ e a = e b := by
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨u, v, huv, hne⟩ := hni
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, huv⟩
    · exact ⟨v, u, h, huv.symm⟩
  obtain ⟨a, b, hab, heab⟩ := hex
  refine ⟨0, (isStructurePolymorphism_iff_forall_rel (L := L)).mpr fun {k} r rows hrows => ?_⟩
  suffices hred : ∀ (m : ℕ) (x : Fin k → ℚ), (Finset.univ.image x).card ≤ m →
      Structure.RelMap r x → Structure.RelMap r (fun _ => (0 : ℚ)) by
    exact hred (Finset.univ.image (rows 0)).card (rows 0) le_rfl (hrows 0)
  intro m
  induction m with
  | zero =>
    intro x hcard hx
    have hemp : (Finset.univ.image x) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hke : IsEmpty (Fin k) := ⟨fun i =>
      Finset.notMem_empty (x i) (hemp ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))⟩
    have heq : x = fun _ => (0 : ℚ) := funext fun i => isEmptyElim i
    exact heq ▸ hx
  | succ m ih =>
    intro x hcard hx
    by_cases hle1 : (Finset.univ.image x).card ≤ 1
    · by_cases hk : k = 0
      · subst hk
        have heq : x = fun _ => (0 : ℚ) := funext fun i => Fin.elim0 i
        exact heq ▸ hx
      · let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
        have hconst : x = fun _ => x i0 := funext fun i =>
          Finset.card_le_one.mp hle1 (x i)
            (Finset.mem_image_of_mem x (Finset.mem_univ i)) (x i0)
            (Finset.mem_image_of_mem x (Finset.mem_univ i0))
        let α : ℚ ≃o ℚ := OrderIso.addRight (-x i0)
        have hα := (htemp.definable_rel r).map_orderIso α hx
        have heq : ⇑α ∘ x = fun _ => (0 : ℚ) := funext fun i => by
          change x i + (-x i0) = 0; rw [congrFun hconst i]; ring
        exact heq ▸ hα
    · obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hle1)
      wlog hvlt : v₁ < v₂ generalizing v₁ v₂
      · exact this v₂ hv₂ v₁ hv₁ hvne.symm (lt_of_le_of_ne (not_lt.mp hvlt) hvne.symm)
      obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![v₁, v₂] ![a, b]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hvlt)
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hab)
      have hα1 : α v₁ = a := hα 0
      have hα2 : α v₂ = b := hα 1
      let y : Fin k → ℚ := fun i => e (α (x i))
      have hy : Structure.RelMap r y :=
        (isEnd_iff L e).mp he r (α ∘ x) ((htemp.definable_rel r).map_orderIso α hx)
      have hcard_lt : (Finset.univ.image y).card < (Finset.univ.image x).card := by
        let S := Finset.univ.image x
        have himg : Finset.univ.image y = S.image (fun q => e (α q)) := by
          ext q; simp [S, y]
        rw [himg]
        have hsub : S.image (fun q => e (α q)) = (S.erase v₂).image (fun q => e (α q)) := by
          ext q; simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨w, hw, rfl⟩
            by_cases hw2 : w = v₂
            · subst hw2; exact ⟨v₁, ⟨hvlt.ne, hv₁⟩, by rw [hα1, hα2, heab]⟩
            · exact ⟨w, ⟨hw2, hw⟩, rfl⟩
          · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
        rw [hsub]
        calc ((S.erase v₂).image (fun q => e (α q))).card
            ≤ (S.erase v₂).card := Finset.card_image_le
          _ < S.card := Finset.card_erase_lt_of_mem hv₂
      exact ih y (by omega) hy

private theorem isPPDefinable_of_end_preserves_and_aut_transitive {L : Language.{u, v}}
    [L.IsRelational] [L.Structure ℚ] [IsTemporalStructure L] {k : ℕ} (R : Set (Fin k → ℚ))
    (hend : ∀ e : ℚ → ℚ, IsEnd L e → ∀ x ∈ R, e ∘ x ∈ R)
    (htrans : ∀ x ∈ R, ∀ y ∈ R, ∃ g : ℚ ≃[L] ℚ, g ∘ x = y) :
    IsPPDefinable L ℚ R := by
  rw [isPPDefinable_iff_forall_polymorphism_of_temporal]
  intro m hm f hf rows hrows
  let j0 : Fin m := ⟨0, hm⟩
  choose g hg using fun j : Fin m => htrans (rows j0) (hrows j0) (rows j) (hrows j)
  let e : ℚ → ℚ := fun q => f (fun j => g j q)
  have he : IsEnd L e := (isEnd_iff L e).mpr fun r x hx =>
    (isStructurePolymorphism_iff_forall_rel.mp hf) r (fun j => (g j) ∘ x)
      (fun j => ((g j).map_rel' r x).mpr hx)
  have hres := hend e he (rows j0) (hrows j0)
  have heq : e ∘ rows j0 = fun i => f (fun j => rows j i) := funext fun i => by
    change f (fun j => g j (rows j0 i)) = f (fun j => rows j i)
    congr 1; ext j; exact congrFun (hg j) i
  exact heq ▸ hres

end EndomorphismBasics

section CyclicInvolution

private theorem rat_sq_ne_two (q : ℚ) : q * q ≠ 2 := by
  intro h
  have hnum : (q.num : ℚ) * q.num = 2 * ((q.den : ℚ) * q.den) := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq] at h; field_simp at h; linarith
  have hint : q.num * q.num = 2 * ((q.den : ℤ) * q.den) := by exact_mod_cast hnum
  have hnat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have h1 := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using h1
  have h2dvd : ∀ k : ℕ, 2 ∣ k * k → 2 ∣ k := fun k ⟨m, hm⟩ => by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r, by omega⟩
    · exfalso
      have hodd : (2 * r + 1) * (2 * r + 1) = 2 * (2 * r * r + 2 * r) + 1 := by ring
      omega
  have h2num : 2 ∣ q.num.natAbs := h2dvd _ ⟨q.den * q.den, hnat⟩
  obtain ⟨a, ha⟩ := h2num
  have hden_eq : q.den * q.den = 2 * (a * a) := by
    have h4 : (2 * a) * (2 * a) = 4 * (a * a) := by ring
    rw [ha, h4] at hnat; omega
  have h2den : 2 ∣ q.den := h2dvd _ ⟨a * a, hden_eq⟩
  have h2dvd1 : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨a, ha⟩ h2den
  rw [q.reduced] at h2dvd1; omega

private def CutPred (x : ℚ) : Prop := x ≤ 0 ∨ x * x < 2

private abbrev LowerCut := {x : ℚ // CutPred x}

private abbrev UpperCut := {x : ℚ // ¬CutPred x}

private theorem not_cutPred_iff (x : ℚ) : ¬CutPred x ↔ 0 < x ∧ 2 < x * x := by
  unfold CutPred
  constructor
  · intro h; push Not at h; exact ⟨h.1, lt_of_le_of_ne h.2 (rat_sq_ne_two x).symm⟩
  · rintro ⟨h1, h2⟩ (h | h) <;> linarith

private theorem lowerCut_denselyOrdered : DenselyOrdered LowerCut := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => ?_⟩
  have hlt : x < y := hxy
  have hmid : CutPred ((x + y) / 2) := by
    rcases hy with hy0 | hy2
    · left; linarith
    · by_cases h0 : (x + y) / 2 ≤ 0
      · exact Or.inl h0
      · right; have : 0 < (x + y) / 2 := lt_of_not_ge h0; have : 0 < y := by linarith
        nlinarith
  exact ⟨⟨(x + y) / 2, hmid⟩, by change x < (x + y) / 2; linarith,
    by change (x + y) / 2 < y; linarith⟩

private theorem lowerCut_noMinOrder : NoMinOrder LowerCut := by
  refine ⟨fun ⟨x, _⟩ => ⟨⟨min x 0 - 1, Or.inl (by linarith [min_le_right x 0])⟩,
    by change min x 0 - 1 < x; linarith [min_le_left x 0]⟩⟩

private theorem lowerCut_noMaxOrder : NoMaxOrder LowerCut := by
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  by_cases hx0 : x ≤ 0
  · exact ⟨⟨1, Or.inr (by norm_num)⟩, by change x < 1; linarith⟩
  · have hxpos : 0 < x := lt_of_not_ge hx0
    have hx2 : x * x < 2 := hx.resolve_left hx0
    let y : ℚ := (2 * x + 2) / (x + 2)
    have hd : 0 < x + 2 := by linarith
    have hgt : x < y := by dsimp [y]; rw [lt_div_iff₀ hd]; nlinarith
    have hy2 : y * y < 2 := by
      dsimp [y]; have hd2 : 0 < (x + 2) * (x + 2) := by positivity
      rw [div_mul_div_comm, div_lt_iff₀ hd2]; nlinarith
    exact ⟨⟨y, Or.inr hy2⟩, hgt⟩

private theorem upperCut_denselyOrdered : DenselyOrdered UpperCut := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => ?_⟩
  have hx' := (not_cutPred_iff x).mp hx; have hy' := (not_cutPred_iff y).mp hy
  have hlt : x < y := hxy
  exact ⟨⟨(x + y) / 2, (not_cutPred_iff _).mpr ⟨by linarith, by nlinarith⟩⟩,
    by change x < (x + y) / 2; linarith, by change (x + y) / 2 < y; linarith⟩

private theorem upperCut_noMinOrder : NoMinOrder UpperCut := by
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  have ⟨hxpos, hx2⟩ := (not_cutPred_iff x).mp hx
  let y : ℚ := (2 * x + 2) / (x + 2)
  have hd : 0 < x + 2 := by linarith
  have hlt : y < x := by dsimp [y]; rw [div_lt_iff₀ hd]; nlinarith
  have hypos : 0 < y := div_pos (by linarith) hd
  have hy2 : 2 < y * y := by
    dsimp [y]; have hd2 : 0 < (x + 2) * (x + 2) := by positivity
    rw [div_mul_div_comm, lt_div_iff₀ hd2]; nlinarith
  exact ⟨⟨y, (not_cutPred_iff y).mpr ⟨hypos, hy2⟩⟩, hlt⟩

private theorem upperCut_noMaxOrder : NoMaxOrder UpperCut := by
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  have ⟨hxpos, hx2⟩ := (not_cutPred_iff x).mp hx
  exact ⟨⟨x + 1, (not_cutPred_iff (x + 1)).mpr ⟨by linarith, by nlinarith⟩⟩,
    by change x < x + 1; linarith⟩

private noncomputable def cutOrderIso : LowerCut ≃o UpperCut :=
  let _ : DenselyOrdered LowerCut := lowerCut_denselyOrdered
  let _ : NoMinOrder LowerCut := lowerCut_noMinOrder
  let _ : NoMaxOrder LowerCut := lowerCut_noMaxOrder
  let _ : Nonempty LowerCut := ⟨⟨0, Or.inl le_rfl⟩⟩
  let _ : DenselyOrdered UpperCut := upperCut_denselyOrdered
  let _ : NoMinOrder UpperCut := upperCut_noMinOrder
  let _ : NoMaxOrder UpperCut := upperCut_noMaxOrder
  let _ : Nonempty UpperCut := ⟨⟨2, (not_cutPred_iff 2).mpr ⟨by norm_num, by norm_num⟩⟩⟩
  Classical.choice (Order.iso_of_countable_dense LowerCut UpperCut)

private noncomputable def cycSwap (x : ℚ) : ℚ :=
  let _ := Classical.propDecidable
  if h : CutPred x then (cutOrderIso ⟨x, h⟩).val else (cutOrderIso.symm ⟨x, h⟩).val

private theorem cycSwap_of_pos {x : ℚ} (h : CutPred x) :
    cycSwap x = (cutOrderIso ⟨x, h⟩).val := by
  unfold cycSwap; split_ifs; rfl

private theorem cycSwap_of_neg {x : ℚ} (h : ¬CutPred x) :
    cycSwap x = (cutOrderIso.symm ⟨x, h⟩).val := by
  unfold cycSwap; split_ifs; rfl

private theorem cycSwap_involutive (x : ℚ) : cycSwap (cycSwap x) = x := by
  by_cases h : CutPred x
  · have h1 : cycSwap x = (cutOrderIso ⟨x, h⟩).val := cycSwap_of_pos h
    have h2 : ¬CutPred (cycSwap x) := h1 ▸ (cutOrderIso ⟨x, h⟩).property
    rw [cycSwap_of_neg h2]
    have hsub : (⟨cycSwap x, h2⟩ : UpperCut) = cutOrderIso ⟨x, h⟩ := Subtype.ext h1
    rw [hsub, cutOrderIso.symm_apply_apply]
  · have h1 : cycSwap x = (cutOrderIso.symm ⟨x, h⟩).val := cycSwap_of_neg h
    have h2 : CutPred (cycSwap x) := h1 ▸ (cutOrderIso.symm ⟨x, h⟩).property
    rw [cycSwap_of_pos h2]
    have hsub : (⟨cycSwap x, h2⟩ : LowerCut) = cutOrderIso.symm ⟨x, h⟩ := Subtype.ext h1
    rw [hsub, cutOrderIso.apply_symm_apply]

private theorem cutPred_lt_not_cutPred {x y : ℚ} (hx : CutPred x) (hy : ¬CutPred y) : x < y := by
  have ⟨hypos, hy2⟩ := (not_cutPred_iff y).mp hy
  rcases hx with hx0 | hx2
  · linarith
  · by_contra hle; have hyx : y ≤ x := not_lt.mp hle; nlinarith

private theorem cycSwap_lt_iff (x y : ℚ) :
    cycSwap x < cycSwap y ↔
      (CutPred x ∧ CutPred y ∧ x < y) ∨
      (¬CutPred x ∧ ¬CutPred y ∧ x < y) ∨
      (¬CutPred x ∧ CutPred y) := by
  by_cases hx : CutPred x <;> by_cases hy : CutPred y
  · rw [cycSwap_of_pos hx, cycSwap_of_pos hy]
    simp only [hx, hy, true_and, not_true_eq_false, false_and, or_false]
    exact cutOrderIso.lt_iff_lt
  · rw [cycSwap_of_pos hx, cycSwap_of_neg hy]
    simp only [hx, hy, false_and, not_true_eq_false, or_false, and_false]
    have hgt : (cutOrderIso.symm ⟨y, hy⟩).val < (cutOrderIso ⟨x, hx⟩).val :=
      cutPred_lt_not_cutPred (cutOrderIso.symm ⟨y, hy⟩).property (cutOrderIso ⟨x, hx⟩).property
    exact iff_of_false hgt.not_gt id
  · rw [cycSwap_of_neg hx, cycSwap_of_pos hy]
    simp only [hx, hy, not_false_eq_true, true_and, and_true, false_and, or_true]
    exact iff_true_intro
      (cutPred_lt_not_cutPred (cutOrderIso.symm ⟨x, hx⟩).property (cutOrderIso ⟨y, hy⟩).property)
  · rw [cycSwap_of_neg hx, cycSwap_of_neg hy]
    simp only [hx, hy, false_and, false_or, not_false_eq_true, true_and, and_false, or_false]
    exact cutOrderIso.symm.lt_iff_lt

private theorem isEnd_neg_of_antiMono_on_ray {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] {e : ℚ → ℚ} (he : IsEnd L e) (a : ℚ)
    (hanti : ∀ x y : ℚ, x < y → y ≤ a → e y < e x) :
    IsEnd L Neg.neg := by
  refine isEnd_of_local_profile Neg.neg fun k x => ?_
  let shift : ℚ := a - (Finset.univ.image x).fold max 0 id
  let α : ℚ ≃o ℚ := OrderIso.addRight shift
  have hle_a : ∀ i : Fin k, α (x i) ≤ a := fun i => by
    have h1 : x i ≤ (Finset.univ.image x).fold max 0 id :=
      (Finset.le_fold_max (x i)).mpr (Or.inr ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i),
        le_rfl⟩)
    change x i + (a - (Finset.univ.image x).fold max 0 id) ≤ a; linarith
  refine ⟨e ∘ α, isEnd_comp he (isEnd_orderIso L α), fun i j => ?_⟩
  simp only [Function.comp_apply, neg_le_neg_iff]
  rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
  · exact iff_of_false (hanti _ _ (α.lt_iff_lt.mpr hlt) (hle_a j)).not_ge hlt.not_ge
  · simp [heq]
  · exact iff_of_true (hanti _ _ (α.lt_iff_lt.mpr hgt) (hle_a i)).le hgt.le

private theorem isEnd_cycSwap_of_split {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] {e : ℚ → ℚ} (he : IsEnd L e) {a b : ℚ} (hab : a < b)
    (hL : ∀ x y : ℚ, x < y → y ≤ a → e x < e y)
    (hR : ∀ x y : ℚ, b ≤ x → x < y → e x < e y)
    (hRL : ∀ x y : ℚ, x ≤ a → b ≤ y → e y < e x) :
    IsEnd L cycSwap := by
  classical
  refine isEnd_of_local_profile cycSwap fun k x => ?_
  let S : Finset ℚ := Finset.univ.image x
  let vals : List ℚ := S.sort (· ≤ ·)
  let r : ℕ := vals.length
  let src : Fin r → ℚ := vals.get
  have hsrc : StrictMono src := fun i j hij =>
    lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (S.pairwise_sort (· ≤ ·)) hij)
      ((List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·))).ne hij.ne)
  let dst : Fin r → ℚ := fun i =>
    if CutPred (src i) then a - ((r : ℚ) - (i.val : ℚ)) else b + (i.val : ℚ)
  have hdst : StrictMono dst := fun i j hij => by
    have hij_q : (i.val : ℚ) < (j.val : ℚ) := Nat.cast_lt.mpr hij
    have hi_le : (i.val : ℚ) < (r : ℚ) := Nat.cast_lt.mpr i.isLt
    have hj_le : (j.val : ℚ) < (r : ℚ) := Nat.cast_lt.mpr j.isLt
    have hsi_lt : src i < src j := hsrc hij
    dsimp only [dst]
    by_cases hi : CutPred (src i) <;> by_cases hj : CutPred (src j)
    · simp only [hi, hj, ↓reduceIte]; linarith
    · simp only [hi, hj, ↓reduceIte]; linarith
    · exfalso; exact (cutPred_lt_not_cutPred hj hi).not_gt hsi_lt
    · simp only [hi, hj, ↓reduceIte]; linarith
  obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating src dst hsrc hdst
  have hα_le : ∀ i : Fin k, CutPred (x i) → α (x i) ≤ a := fun i hci => by
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp
      ((S.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem x (Finset.mem_univ i)))
    have hs : src idx = x i := hidx
    rw [← hs, hα idx]; simp only [dst, hs ▸ hci, ↓reduceIte]
    have : (idx.val : ℚ) < (r : ℚ) := Nat.cast_lt.mpr idx.isLt; linarith
  have hα_ge : ∀ i : Fin k, ¬CutPred (x i) → b ≤ α (x i) := fun i hci => by
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp
      ((S.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem x (Finset.mem_univ i)))
    have hs : src idx = x i := hidx
    rw [← hs, hα idx]; simp only [dst, hs ▸ hci, ↓reduceIte]
    have : (0 : ℚ) ≤ (idx.val : ℚ) := Nat.cast_nonneg _; linarith
  refine ⟨e ∘ α, isEnd_comp he (isEnd_orderIso L α), fun i j => ?_⟩
  simp only [Function.comp_apply]
  suffices hlt : ∀ u v : Fin k, e (α (x u)) < e (α (x v)) ↔ cycSwap (x u) < cycSwap (x v) by
    rw [← not_lt, ← not_lt, hlt j i]
  intro u v; rw [cycSwap_lt_iff]
  by_cases hu : CutPred (x u) <;> by_cases hv : CutPred (x v)
  · simp only [hu, hv, true_and, not_true_eq_false, false_and, or_false]
    rcases lt_trichotomy (x u) (x v) with h | h | h
    · exact iff_of_true (hL _ _ (α.lt_iff_lt.mpr h) (hα_le v hv)) h
    · simp [h]
    · exact iff_of_false (hL _ _ (α.lt_iff_lt.mpr h) (hα_le u hu)).not_gt h.not_gt
  · simp only [hu, hv, false_and, not_true_eq_false, or_false, and_false]
    exact iff_of_false (hRL _ _ (hα_le u hu) (hα_ge v hv)).not_gt id
  · simp only [hu, hv, not_false_eq_true, true_and, and_true, false_and, or_true]
    exact iff_true_intro (hRL _ _ (hα_le v hv) (hα_ge u hu))
  · simp only [hu, hv, false_and, false_or, not_false_eq_true, true_and, and_false, or_false]
    rcases lt_trichotomy (x u) (x v) with h | h | h
    · exact iff_of_true (hR _ _ (hα_ge u hu) (α.lt_iff_lt.mpr h)) h
    · simp [h]
    · exact iff_of_false (hR _ _ (hα_ge v hv) (α.lt_iff_lt.mpr h)).not_gt h.not_gt

end CyclicInvolution

section FourCanonicalCases

private theorem aut_transitive_relLt {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] :
    ∀ x ∈ relLt, ∀ y ∈ relLt, ∃ g : ℚ ≃[L] ℚ, g ∘ x = y := by
  intro x hx y hy
  obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating x y
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hx)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hy)
  exact ⟨equivOfOrderIso L α, funext hα⟩

private theorem aut_transitive_relBetw {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] (hneg : IsEnd L Neg.neg) :
    ∀ x ∈ relBetw, ∀ y ∈ relBetw, ∃ g : ℚ ≃[L] ℚ, g ∘ x = y := by
  let gNeg : ℚ ≃[L] ℚ := equivOfInvolutionEnd L Neg.neg neg_neg hneg
  have hto_inc : ∀ x ∈ relBetw, ∃ g : ℚ ≃[L] ℚ, g ∘ x = ![0, 1, 2] := by
    rintro x (⟨h01, h12⟩ | ⟨h21, h10⟩)
    · obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating x ![0, 1, 2]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      exact ⟨equivOfOrderIso L α, funext hα⟩
    · obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating (fun i => -x i) ![0, 1, 2]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      exact ⟨(equivOfOrderIso L α).comp gNeg, funext hα⟩
  intro x hx y hy
  obtain ⟨gx, hgx⟩ := hto_inc x hx; obtain ⟨gy, hgy⟩ := hto_inc y hy
  refine ⟨gy.symm.comp gx, funext fun i => ?_⟩
  change gy.symm (gx (x i)) = y i
  have h1 : gx (x i) = ![0, 1, 2] i := congrFun hgx i
  have h2 : gy (y i) = ![0, 1, 2] i := congrFun hgy i
  rw [h1, ← h2, gy.symm_apply_apply]

private theorem aut_transitive_relCycl {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] (hcyc : IsEnd L cycSwap) :
    ∀ x ∈ relCycl, ∀ y ∈ relCycl, ∃ g : ℚ ≃[L] ℚ, g ∘ x = y := by
  let gCyc : ℚ ≃[L] ℚ := equivOfInvolutionEnd L cycSwap cycSwap_involutive hcyc
  have hto_inc : ∀ x ∈ relCycl, ∃ g : ℚ ≃[L] ℚ, g ∘ x = ![0, 1, 2] := by
    intro x hx
    have hfrom_inc : ∀ z : Fin 3 → ℚ, z 0 < z 1 → z 1 < z 2 →
        ∃ α : ℚ ≃o ℚ, α ∘ z = ![0, 1, 2] := fun z h01 h12 => by
      obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating z ![0, 1, 2]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      exact ⟨α, funext hα⟩
    rcases hx with ⟨h01, h12⟩ | ⟨h12, h20⟩ | ⟨h20, h01⟩
    · obtain ⟨α, hα⟩ := hfrom_inc x h01 h12; exact ⟨equivOfOrderIso L α, hα⟩
    · obtain ⟨α₁, hα₁⟩ := exists_rat_orderIso_interpolating ![x 1, x 2, x 0] ![0, 1, 2]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      let z : Fin 3 → ℚ := fun i => cycSwap (α₁ (x i))
      have hz01 : z 0 < z 1 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 0) = 2 from hα₁ 2, show α₁ (x 1) = 0 from hα₁ 0]
        exact Or.inr (Or.inr ⟨(not_cutPred_iff 2).mpr ⟨by norm_num, by norm_num⟩, Or.inl le_rfl⟩)
      have hz12 : z 1 < z 2 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 1) = 0 from hα₁ 0, show α₁ (x 2) = 1 from hα₁ 1]
        exact Or.inl ⟨Or.inl le_rfl, Or.inr (by norm_num), by norm_num⟩
      obtain ⟨α₂, hα₂⟩ := hfrom_inc z hz01 hz12
      exact ⟨(equivOfOrderIso L α₂).comp (gCyc.comp (equivOfOrderIso L α₁)), hα₂⟩
    · obtain ⟨α₁, hα₁⟩ := exists_rat_orderIso_interpolating ![x 2, x 0, x 1] ![0, 2, 3]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      let z : Fin 3 → ℚ := fun i => cycSwap (α₁ (x i))
      have hz01 : z 0 < z 1 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 0) = 2 from hα₁ 1, show α₁ (x 1) = 3 from hα₁ 2]
        exact Or.inr (Or.inl ⟨(not_cutPred_iff 2).mpr ⟨by norm_num, by norm_num⟩,
          (not_cutPred_iff 3).mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩)
      have hz12 : z 1 < z 2 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 1) = 3 from hα₁ 2, show α₁ (x 2) = 0 from hα₁ 0]
        exact Or.inr (Or.inr ⟨(not_cutPred_iff 3).mpr ⟨by norm_num, by norm_num⟩, Or.inl le_rfl⟩)
      obtain ⟨α₂, hα₂⟩ := hfrom_inc z hz01 hz12
      exact ⟨(equivOfOrderIso L α₂).comp (gCyc.comp (equivOfOrderIso L α₁)), hα₂⟩
  intro x hx y hy
  obtain ⟨gx, hgx⟩ := hto_inc x hx; obtain ⟨gy, hgy⟩ := hto_inc y hy
  refine ⟨gy.symm.comp gx, funext fun i => ?_⟩
  change gy.symm (gx (x i)) = y i
  have h1 : gx (x i) = ![0, 1, 2] i := congrFun hgx i
  have h2 : gy (y i) = ![0, 1, 2] i := congrFun hgy i
  rw [h1, ← h2, gy.symm_apply_apply]

private theorem aut_transitive_relSep {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] (hneg : IsEnd L Neg.neg) (hcyc : IsEnd L cycSwap) :
    ∀ x ∈ relSep, ∀ y ∈ relSep, ∃ g : ℚ ≃[L] ℚ, g ∘ x = y := by
  let gNeg : ℚ ≃[L] ℚ := equivOfInvolutionEnd L Neg.neg neg_neg hneg
  let gCyc : ℚ ≃[L] ℚ := equivOfInvolutionEnd L cycSwap cycSwap_involutive hcyc
  have hcyc_pos : ∀ (x : Fin 4 → ℚ),
      (x 0 < x 2 ∧ x 2 < x 1 ∧ x 1 < x 3) ∨ (x 2 < x 1 ∧ x 1 < x 3 ∧ x 3 < x 0) ∨
      (x 1 < x 3 ∧ x 3 < x 0 ∧ x 0 < x 2) ∨ (x 3 < x 0 ∧ x 0 < x 2 ∧ x 2 < x 1) →
      ∃ g : ℚ ≃[L] ℚ, g ∘ x = ![0, 2, 1, 3] := by
    have hfrom_std : ∀ z : Fin 4 → ℚ, z 0 < z 2 → z 2 < z 1 → z 1 < z 3 →
        ∃ α : ℚ ≃o ℚ, α ∘ z = ![0, 2, 1, 3] := fun z h02 h21 h13 => by
      obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![z 0, z 2, z 1, z 3] ![0, 1, 2, 3]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      refine ⟨α, funext fun i => ?_⟩
      fin_cases i <;> [exact hα 0; exact hα 2; exact hα 1; exact hα 3]
    rintro x (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · obtain ⟨α, hα⟩ := hfrom_std x h1 h2 h3; exact ⟨equivOfOrderIso L α, hα⟩
    · obtain ⟨α₁, hα₁⟩ := exists_rat_orderIso_interpolating ![x 2, x 1, x 3, x 0] ![-1, 0, 1, 2]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      let z : Fin 4 → ℚ := fun i => cycSwap (α₁ (x i))
      have hz02 : z 0 < z 2 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 0) = 2 from hα₁ 3, show α₁ (x 2) = -1 from hα₁ 0]
        exact Or.inr (Or.inr ⟨(not_cutPred_iff 2).mpr ⟨by norm_num, by norm_num⟩,
          Or.inl (by norm_num)⟩)
      have hz21 : z 2 < z 1 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 2) = -1 from hα₁ 0, show α₁ (x 1) = 0 from hα₁ 1]
        exact Or.inl ⟨Or.inl (by norm_num), Or.inl le_rfl, by norm_num⟩
      have hz13 : z 1 < z 3 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 1) = 0 from hα₁ 1, show α₁ (x 3) = 1 from hα₁ 2]
        exact Or.inl ⟨Or.inl le_rfl, Or.inr (by norm_num), by norm_num⟩
      obtain ⟨α₂, hα₂⟩ := hfrom_std z hz02 hz21 hz13
      exact ⟨(equivOfOrderIso L α₂).comp (gCyc.comp (equivOfOrderIso L α₁)), hα₂⟩
    · obtain ⟨α₁, hα₁⟩ := exists_rat_orderIso_interpolating ![x 1, x 3, x 0, x 2] ![0, 1, 2, 3]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      let z : Fin 4 → ℚ := fun i => cycSwap (α₁ (x i))
      have hz02 : z 0 < z 2 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 0) = 2 from hα₁ 2, show α₁ (x 2) = 3 from hα₁ 3]
        exact Or.inr (Or.inl ⟨(not_cutPred_iff 2).mpr ⟨by norm_num, by norm_num⟩,
          (not_cutPred_iff 3).mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩)
      have hz21 : z 2 < z 1 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 2) = 3 from hα₁ 3, show α₁ (x 1) = 0 from hα₁ 0]
        exact Or.inr (Or.inr ⟨(not_cutPred_iff 3).mpr ⟨by norm_num, by norm_num⟩, Or.inl le_rfl⟩)
      have hz13 : z 1 < z 3 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 1) = 0 from hα₁ 0, show α₁ (x 3) = 1 from hα₁ 1]
        exact Or.inl ⟨Or.inl le_rfl, Or.inr (by norm_num), by norm_num⟩
      obtain ⟨α₂, hα₂⟩ := hfrom_std z hz02 hz21 hz13
      exact ⟨(equivOfOrderIso L α₂).comp (gCyc.comp (equivOfOrderIso L α₁)), hα₂⟩
    · obtain ⟨α₁, hα₁⟩ := exists_rat_orderIso_interpolating ![x 3, x 0, x 2, x 1] ![0, 2, 3, 4]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith))
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num))
      let z : Fin 4 → ℚ := fun i => cycSwap (α₁ (x i))
      have hz02 : z 0 < z 2 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 0) = 2 from hα₁ 1, show α₁ (x 2) = 3 from hα₁ 2]
        exact Or.inr (Or.inl ⟨(not_cutPred_iff 2).mpr ⟨by norm_num, by norm_num⟩,
          (not_cutPred_iff 3).mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩)
      have hz21 : z 2 < z 1 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 2) = 3 from hα₁ 2, show α₁ (x 1) = 4 from hα₁ 3]
        exact Or.inr (Or.inl ⟨(not_cutPred_iff 3).mpr ⟨by norm_num, by norm_num⟩,
          (not_cutPred_iff 4).mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩)
      have hz13 : z 1 < z 3 := by
        dsimp [z]; rw [cycSwap_lt_iff, show α₁ (x 1) = 4 from hα₁ 3, show α₁ (x 3) = 0 from hα₁ 0]
        exact Or.inr (Or.inr ⟨(not_cutPred_iff 4).mpr ⟨by norm_num, by norm_num⟩, Or.inl le_rfl⟩)
      obtain ⟨α₂, hα₂⟩ := hfrom_std z hz02 hz21 hz13
      exact ⟨(equivOfOrderIso L α₂).comp (gCyc.comp (equivOfOrderIso L α₁)), hα₂⟩
  have hto_std : ∀ x ∈ relSep, ∃ g : ℚ ≃[L] ℚ, g ∘ x = ![0, 2, 1, 3] := by
    intro x hx; rw [mem_relSep_iff] at hx
    rcases hx with h | h | h | h | h | h | h | h
    · exact hcyc_pos x (Or.inl h)
    · obtain ⟨g, hg⟩ := hcyc_pos (fun i => -x i) (Or.inr (Or.inr (Or.inr
        ⟨neg_lt_neg h.2.2, neg_lt_neg h.2.1, neg_lt_neg h.1⟩)))
      exact ⟨g.comp gNeg, hg⟩
    · obtain ⟨g, hg⟩ := hcyc_pos (fun i => -x i) (Or.inr (Or.inl
        ⟨neg_lt_neg h.2.2, neg_lt_neg h.2.1, neg_lt_neg h.1⟩))
      exact ⟨g.comp gNeg, hg⟩
    · exact hcyc_pos x (Or.inr (Or.inr (Or.inl h)))
    · obtain ⟨g, hg⟩ := hcyc_pos (fun i => -x i) (Or.inr (Or.inr (Or.inl
        ⟨neg_lt_neg h.2.2, neg_lt_neg h.2.1, neg_lt_neg h.1⟩)))
      exact ⟨g.comp gNeg, hg⟩
    · exact hcyc_pos x (Or.inr (Or.inl h))
    · exact hcyc_pos x (Or.inr (Or.inr (Or.inr h)))
    · obtain ⟨g, hg⟩ := hcyc_pos (fun i => -x i) (Or.inl
        ⟨neg_lt_neg h.2.2, neg_lt_neg h.2.1, neg_lt_neg h.1⟩)
      exact ⟨g.comp gNeg, hg⟩
  intro x hx y hy
  obtain ⟨gx, hgx⟩ := hto_std x hx; obtain ⟨gy, hgy⟩ := hto_std y hy
  refine ⟨gy.symm.comp gx, funext fun i => ?_⟩
  change gy.symm (gx (x i)) = y i
  have h1 : gx (x i) = ![0, 2, 1, 3] i := congrFun hgx i
  have h2 : gy (y i) = ![0, 2, 1, 3] i := congrFun hgy i
  rw [h1, ← h2, gy.symm_apply_apply]

private theorem antiMono_of_preserves_relBetw_of_not_lt {e : ℚ → ℚ}
    (hbetw : ∀ x ∈ relBetw, e ∘ x ∈ relBetw) {a b : ℚ} (hab : a < b) (heba : e b < e a) :
    ∀ x y : ℚ, x < y → e y < e x := by
  have hgt_b : ∀ c : ℚ, b < c → e c < e b := fun c hbc => by
    have hb := hbetw ![a, b, c] (Or.inl ⟨hab, hbc⟩)
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp at h1 h2 <;> linarith
  have hlt_a : ∀ c : ℚ, c < a → e a < e c := fun c hca => by
    have hb := hbetw ![c, a, b] (Or.inl ⟨hca, hab⟩)
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp at h1 h2 <;> linarith
  intro x y hxy
  let u : ℚ := min a x - 1; let v : ℚ := max b y + 1
  have hua : u < a := by dsimp [u]; linarith [min_le_left a x]
  have hux : u < x := by dsimp [u]; linarith [min_le_right a x]
  have hbv : b < v := by dsimp [v]; linarith [le_max_left b y]
  have hyv : y < v := by dsimp [v]; linarith [le_max_right b y]
  have hevu : e v < e u := (hgt_b v hbv).trans (heba.trans (hlt_a u hua))
  have hevx : e v < e x := by
    have hb := hbetw ![u, x, v] (Or.inl ⟨hux, hxy.trans hyv⟩)
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp at h1 h2 <;> linarith
  have hb := hbetw ![x, y, v] (Or.inl ⟨hxy, hyv⟩)
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp at h1 h2 <;> linarith

private theorem split_of_preserves_relCycl_of_not_betw {e : ℚ → ℚ}
    (hcyc : ∀ x ∈ relCycl, e ∘ x ∈ relCycl)
    {a b c : ℚ} (hab : a < b) (hbc : b < c) (hnbetw : ¬(e ∘ ![a, b, c]) ∈ relBetw) :
    ∃ u v : ℚ, u < v ∧
      (∀ x y : ℚ, x < y → y ≤ u → e x < e y) ∧
      (∀ x y : ℚ, v ≤ x → x < y → e x < e y) ∧
      (∀ x y : ℚ, x ≤ u → v ≤ y → e y < e x) := by
  have hcase : ∃ u v : ℚ, u < v ∧ e v < e u := by
    rcases hcyc ![a, b, c] (Or.inl ⟨hab, hbc⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact False.elim (hnbetw (Or.inl ⟨h1, h2⟩))
    · dsimp at h1 h2; exact ⟨a, b, hab, h1.trans h2⟩
    · dsimp at h1 h2; exact ⟨b, c, hbc, h1.trans h2⟩
  obtain ⟨u, v, huv, hevu⟩ := hcase
  have hlt_u : ∀ x : ℚ, x < u → e v < e x ∧ e x < e u := fun x hxu => by
    rcases hcyc ![x, u, v] (Or.inl ⟨hxu, huv⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      dsimp at h1 h2
    · linarith
    · linarith
    · exact ⟨h1, h2⟩
  have hgt_v : ∀ y : ℚ, v < y → e v < e y ∧ e y < e u := fun y hvy => by
    rcases hcyc ![u, v, y] (Or.inl ⟨huv, hvy⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      dsimp at h1 h2
    · linarith
    · exact ⟨h1, h2⟩
    · linarith
  refine ⟨u, v, huv, ?_, ?_, ?_⟩
  · intro x y hxy hyu
    rcases eq_or_lt_of_le hyu with rfl | hyu'
    · exact (hlt_u x hxy).2
    · have hx := hlt_u x (hxy.trans hyu'); have hy := hlt_u y hyu'
      rcases hcyc ![x, y, u] (Or.inl ⟨hxy, hyu'⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        dsimp at h1 h2 <;> linarith
  · intro x y hvx hxy
    rcases eq_or_lt_of_le hvx with rfl | hvx'
    · exact (hgt_v y hxy).1
    · have hx := hgt_v x hvx'; have hy := hgt_v y (hvx'.trans hxy)
      rcases hcyc ![v, x, y] (Or.inl ⟨hvx', hxy⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        dsimp at h1 h2 <;> linarith
  · intro x y hxu hvy
    rcases eq_or_lt_of_le hxu with rfl | hxu' <;> rcases eq_or_lt_of_le hvy with rfl | hvy'
    · exact hevu
    · exact (hgt_v y hvy').2
    · exact (hlt_u x hxu').1
    · have hx := hlt_u x hxu'; have hy := hgt_v y hvy'
      rcases hcyc ![x, v, y] (Or.inl ⟨hxu'.trans huv, hvy'⟩) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp at h1 h2 <;> linarith

private theorem preserves_or_reverses_relCycl_of_preserves_relSep {e : ℚ → ℚ}
    (hsep : ∀ x ∈ relSep, e ∘ x ∈ relSep) :
    (∀ x ∈ relCycl, e ∘ x ∈ relCycl) ∨ (∀ x ∈ relCycl, (Neg.neg ∘ e) ∘ x ∈ relCycl) := by
  have h4 : ∀ a b c d : ℚ, a < b → b < c → c < d →
      ((e ∘ ![a, b, c]) ∈ relCycl ∧ (e ∘ ![b, c, d]) ∈ relCycl) ∨
      ((Neg.neg ∘ e ∘ ![a, b, c]) ∈ relCycl ∧ (Neg.neg ∘ e ∘ ![b, c, d]) ∈ relCycl) := by
    intro a b c d hab hbc hcd
    have hs := hsep ![a, c, b, d] (Or.inl ⟨hab, hbc, hcd⟩)
    rw [mem_relSep_iff] at hs
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hs
    rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨Or.inl ⟨h1, h2⟩, Or.inl ⟨h2, h3⟩⟩
    · exact Or.inr ⟨Or.inl ⟨neg_lt_neg h2, neg_lt_neg h1⟩,
        Or.inr (Or.inr ⟨neg_lt_neg (h2.trans h3), neg_lt_neg h1⟩)⟩
    · exact Or.inr ⟨Or.inr (Or.inl ⟨neg_lt_neg h3, neg_lt_neg (h1.trans h2)⟩),
        Or.inl ⟨neg_lt_neg h3, neg_lt_neg h2⟩⟩
    · exact Or.inl ⟨Or.inr (Or.inr ⟨h1.trans h2, h3⟩), Or.inr (Or.inl ⟨h1, h2.trans h3⟩)⟩
    · exact Or.inr ⟨Or.inr (Or.inr ⟨neg_lt_neg (h2.trans h3), neg_lt_neg h1⟩),
        Or.inr (Or.inl ⟨neg_lt_neg h3, neg_lt_neg (h1.trans h2)⟩)⟩
    · exact Or.inl ⟨Or.inr (Or.inl ⟨h1, h2.trans h3⟩), Or.inl ⟨h1, h2⟩⟩
    · exact Or.inl ⟨Or.inl ⟨h2, h3⟩, Or.inr (Or.inr ⟨h1.trans h2, h3⟩)⟩
    · exact Or.inr ⟨Or.inl ⟨neg_lt_neg h3, neg_lt_neg h2⟩, Or.inl ⟨neg_lt_neg h2, neg_lt_neg h1⟩⟩
  have hdisj : ∀ x : Fin 3 → ℚ, ¬((e ∘ x) ∈ relCycl ∧ (Neg.neg ∘ e ∘ x) ∈ relCycl) := by
    rintro x ⟨h1, h2⟩
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      simp only [Function.comp_apply, neg_lt_neg_iff] at a1 a2 b1 b2 <;> linarith
  have hstep1 : ∀ a b c d : ℚ, a < b → b < c → c < d →
      ((e ∘ ![a, b, c]) ∈ relCycl ↔ (e ∘ ![b, c, d]) ∈ relCycl) := fun a b c d hab hbc hcd => by
    rcases h4 a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1 h2
    · exact iff_of_false (fun h => hdisj _ ⟨h, h1⟩) (fun h => hdisj _ ⟨h, h2⟩)
  have hinc_eq : ∀ a b c a' b' c' : ℚ, a < b → b < c → a' < b' → b' < c' →
      ((e ∘ ![a, b, c]) ∈ relCycl ↔ (e ∘ ![a', b', c']) ∈ relCycl) := by
    intro a b c a' b' c' hab hbc ha'b' hb'c'
    let M₁ : ℚ := max c c' + 1; let M₂ : ℚ := M₁ + 1; let M₃ : ℚ := M₂ + 1
    have hc1 : c < M₁ := by dsimp [M₁]; linarith [le_max_left c c']
    have hc'1 : c' < M₁ := by dsimp [M₁]; linarith [le_max_right c c']
    have h12 : M₁ < M₂ := by dsimp [M₂]; linarith
    have h23 : M₂ < M₃ := by dsimp [M₃]; linarith
    exact ((hstep1 a b c M₁ hab hbc hc1).trans ((hstep1 b c M₁ M₂ hbc hc1 h12).trans
      (hstep1 c M₁ M₂ M₃ hc1 h12 h23))).trans
      ((hstep1 a' b' c' M₁ ha'b' hb'c' hc'1).trans ((hstep1 b' c' M₁ M₂ hb'c' hc'1 h12).trans
        (hstep1 c' M₁ M₂ M₃ hc'1 h12 h23))).symm
  have hall_or : ∀ a b c : ℚ, a < b → b < c →
      (e ∘ ![a, b, c]) ∈ relCycl ∨ (Neg.neg ∘ e ∘ ![a, b, c]) ∈ relCycl := fun a b c hab hbc =>
    (h4 a b c (c + 1) hab hbc (by linarith)).imp And.left And.left
  have hrot : ∀ (f : ℚ → ℚ) (x : Fin 3 → ℚ),
      (∀ a b c : ℚ, a < b → b < c → (f ∘ ![a, b, c]) ∈ relCycl) →
      x ∈ relCycl → (f ∘ x) ∈ relCycl := by
    rintro f x hf (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · convert hf (x 0) (x 1) (x 2) h1 h2 using 1; ext i; fin_cases i <;> rfl
    · rcases hf (x 1) (x 2) (x 0) h1 h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inr (Or.inl ⟨a1, a2⟩)
      · exact Or.inr (Or.inr ⟨a1, a2⟩)
      · exact Or.inl ⟨a1, a2⟩
    · rcases hf (x 2) (x 0) (x 1) h1 h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inr (Or.inr ⟨a1, a2⟩)
      · exact Or.inl ⟨a1, a2⟩
      · exact Or.inr (Or.inl ⟨a1, a2⟩)
  by_cases h0 : (e ∘ ![0, 1, 2]) ∈ relCycl
  · exact Or.inl fun x hx => hrot e x (fun a b c hab hbc =>
      (hinc_eq a b c 0 1 2 hab hbc (by norm_num) (by norm_num)).mpr h0) hx
  · exact Or.inr fun x hx => hrot (Neg.neg ∘ e) x (fun a b c hab hbc =>
      (hall_or a b c hab hbc).resolve_left fun hc =>
        h0 ((hinc_eq a b c 0 1 2 hab hbc (by norm_num) (by norm_num)).mp hc)) hx

end FourCanonicalCases

/-- **Endomorphism classification for temporal structures** (Bodirsky and Kára 2009, Theorem 20;
Cameron 1976). Every temporal structure `(L, ℚ)` either has a constant endomorphism, primitively
positively defines one of `<`, `Cycl`, `Betw`, `Sep`, or is preserved by all permutations of `ℚ`. -/
theorem temporal_endomorphism_classification (L : Language.{u, v}) [L.IsRelational]
    [L.Structure ℚ] [IsTemporalStructure L] :
    HasConstantEndomorphism L ℚ ∨
    IsPPDefinable L ℚ relLt ∨
    IsPPDefinable L ℚ relCycl ∨
    IsPPDefinable L ℚ relBetw ∨
    IsPPDefinable L ℚ relSep ∨
    IsPreservedByAllPermutations L ℚ := by
  by_cases hni : ∃ e : ℚ → ℚ, IsEnd L e ∧ ¬Function.Injective e
  · obtain ⟨e, he, hnie⟩ := hni
    exact Or.inl (hasConstantEndomorphism_of_not_injective_end he hnie)
  push Not at hni
  by_cases hlt : ∀ e : ℚ → ℚ, IsEnd L e → ∀ x ∈ relLt, e ∘ x ∈ relLt
  · exact Or.inr (Or.inl (isPPDefinable_of_end_preserves_and_aut_transitive relLt hlt
      aut_transitive_relLt))
  by_cases hbetw : ∀ e : ℚ → ℚ, IsEnd L e → ∀ x ∈ relBetw, e ∘ x ∈ relBetw
  · push Not at hlt
    obtain ⟨e₁, he₁, x, hx, hnx⟩ := hlt
    have heba : e₁ (x 1) < e₁ (x 0) :=
      lt_of_le_of_ne (not_lt.mp hnx) ((hni e₁ he₁).ne hx.ne).symm
    have hanti := antiMono_of_preserves_relBetw_of_not_lt (hbetw e₁ he₁) hx heba
    have hneg : IsEnd L Neg.neg := isEnd_neg_of_antiMono_on_ray he₁ 0 fun u v huv _ => hanti u v huv
    exact Or.inr (Or.inr (Or.inr (Or.inl (isPPDefinable_of_end_preserves_and_aut_transitive
      relBetw hbetw (aut_transitive_relBetw hneg)))))
  have hnbetw_inc : ∃ (e : ℚ → ℚ) (a b c : ℚ), IsEnd L e ∧ a < b ∧ b < c ∧
      ¬(e ∘ ![a, b, c]) ∈ relBetw := by
    push Not at hbetw
    obtain ⟨e, he, x, hx, hnx⟩ := hbetw
    rcases hx with ⟨h01, h12⟩ | ⟨h21, h10⟩
    · refine ⟨e, x 0, x 1, x 2, he, h01, h12, fun h => hnx ?_⟩
      convert h using 1; ext i; fin_cases i <;> rfl
    · refine ⟨e, x 2, x 1, x 0, he, h21, h10, fun h => hnx ?_⟩
      rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inr ⟨a1, a2⟩
      · exact Or.inl ⟨a1, a2⟩
  by_cases hcyc : ∀ e : ℚ → ℚ, IsEnd L e → ∀ x ∈ relCycl, e ∘ x ∈ relCycl
  · obtain ⟨e₂, a, b, c, he₂, hab, hbc, hnb⟩ := hnbetw_inc
    obtain ⟨u, v, huv, hL, hR, hRL⟩ := split_of_preserves_relCycl_of_not_betw (hcyc e₂ he₂)
      hab hbc hnb
    have hcyc_end : IsEnd L cycSwap := isEnd_cycSwap_of_split he₂ huv hL hR hRL
    exact Or.inr (Or.inr (Or.inl (isPPDefinable_of_end_preserves_and_aut_transitive relCycl hcyc
      (aut_transitive_relCycl hcyc_end))))
  by_cases hsep : ∀ e : ℚ → ℚ, IsEnd L e → ∀ x ∈ relSep, e ∘ x ∈ relSep
  · push Not at hcyc
    obtain ⟨e₃, he₃, x₃, hx₃, hnx₃⟩ := hcyc
    have hrev₃ : ∀ x ∈ relCycl, (Neg.neg ∘ e₃) ∘ x ∈ relCycl :=
      (preserves_or_reverses_relCycl_of_preserves_relSep (hsep e₃ he₃)).resolve_left fun h =>
        hnx₃ (h x₃ hx₃)
    have hneg : IsEnd L Neg.neg := by
      by_cases hanti : ∀ a b : ℚ, a < b → e₃ b < e₃ a
      · exact isEnd_neg_of_antiMono_on_ray he₃ 0 fun u v huv _ => hanti u v huv
      · push Not at hanti
        obtain ⟨a, b, hab, hle⟩ := hanti
        have heab : e₃ a < e₃ b := lt_of_le_of_ne hle ((hni e₃ he₃).ne hab.ne)
        have hnb3 : ¬((Neg.neg ∘ e₃) ∘ ![a, b, b + 1]) ∈ relBetw := by
          have hc3 := hrev₃ ![a, b, b + 1] (Or.inl ⟨hab, show b < b + 1 by linarith⟩)
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              neg_lt_neg_iff] at h1; linarith
          · rcases hc3 with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
              simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
                neg_lt_neg_iff] at h1 h2 c1 c2 <;>
              linarith
        obtain ⟨u, _, _, hL, _, _⟩ := split_of_preserves_relCycl_of_not_betw hrev₃
          hab (by linarith) hnb3
        exact isEnd_neg_of_antiMono_on_ray he₃ u fun x y hxy hyu =>
          neg_lt_neg_iff.mp (hL x y hxy hyu)
    obtain ⟨e₂, a, b, c, he₂, hab, hbc, hnb⟩ := hnbetw_inc
    have hcyc_end : IsEnd L cycSwap := by
      rcases preserves_or_reverses_relCycl_of_preserves_relSep (hsep e₂ he₂) with hpr | hrv
      · obtain ⟨u, v, huv, hL, hR, hRL⟩ := split_of_preserves_relCycl_of_not_betw hpr hab hbc hnb
        exact isEnd_cycSwap_of_split he₂ huv hL hR hRL
      · have hnb' : ¬((Neg.neg ∘ e₂) ∘ ![a, b, c]) ∈ relBetw := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_lt_neg_iff] at h1 h2
            exact hnb (Or.inr ⟨h2, h1⟩)
          · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_lt_neg_iff] at h1 h2
            exact hnb (Or.inl ⟨h2, h1⟩)
        obtain ⟨u, v, huv, hL, hR, hRL⟩ := split_of_preserves_relCycl_of_not_betw hrv hab hbc hnb'
        exact isEnd_cycSwap_of_split (isEnd_comp hneg he₂) huv hL hR hRL
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (isPPDefinable_of_end_preserves_and_aut_transitive relSep hsep
        (aut_transitive_relSep hneg hcyc_end))))))
  · push Not at hsep
    obtain ⟨e₄, he₄, x, hx, hnx⟩ := hsep
    have hsep_std : ∃ u : Fin 4 → ℚ, StrictMono u ∧
        ¬(![e₄ (u 0), e₄ (u 2), e₄ (u 1), e₄ (u 3)] ∈ relSep) := by
      have hmk : ∀ a b c d : ℚ, a < b → b < c → c < d →
          ¬(![e₄ a, e₄ c, e₄ b, e₄ d] ∈ relSep) →
          ∃ u : Fin 4 → ℚ, StrictMono u ∧ ¬(![e₄ (u 0), e₄ (u 2), e₄ (u 1), e₄ (u 3)] ∈ relSep) :=
        fun a b c d hab hbc hcd hn =>
          ⟨![a, b, c, d], fun i j hij => by
            fin_cases i <;> fin_cases j <;>
              first | exact absurd hij (by decide) | (dsimp; linarith), hn⟩
      have hrelSep_symm : ∀ (a b c d : ℚ), ![a, b, c, d] ∈ relSep →
          ![b, a, c, d] ∈ relSep ∧ ![a, b, d, c] ∈ relSep ∧ ![c, d, a, b] ∈ relSep := by
        intro a b c d h
        rw [mem_relSep_iff] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
        refine ⟨?_, ?_, ?_⟩
        · rw [mem_relSep_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          rcases h with h | h | h | h | h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · rw [mem_relSep_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          rcases h with h | h | h | h | h | h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · rw [mem_relSep_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          rcases h with h | h | h | h | h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      have hex_eq : ∀ a b c d : ℚ, ![a, b, c, d] = e₄ ∘ x → ![a, b, c, d] ∉ relSep :=
        fun _ _ _ _ heq h => hnx (heq ▸ h)
      have hvec : ![e₄ (x 0), e₄ (x 1), e₄ (x 2), e₄ (x 3)] = e₄ ∘ x := by
        ext i; fin_cases i <;> rfl
      have hn0 : ![e₄ (x 0), e₄ (x 1), e₄ (x 2), e₄ (x 3)] ∉ relSep := hex_eq _ _ _ _ hvec
      rw [mem_relSep_iff] at hx
      rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hmk (x 0) (x 2) (x 1) (x 3) h1 h2 h3 hn0
      · exact hmk (x 1) (x 2) (x 0) (x 3) h1 h2 h3 fun h => hn0 (hrelSep_symm _ _ _ _ h).1
      · exact hmk (x 0) (x 3) (x 1) (x 2) h1 h2 h3 fun h => hn0 (hrelSep_symm _ _ _ _ h).2.1
      · exact hmk (x 1) (x 3) (x 0) (x 2) h1 h2 h3 fun h =>
          hn0 (hrelSep_symm _ _ _ _ (hrelSep_symm _ _ _ _ h).2.1).1
      · exact hmk (x 2) (x 0) (x 3) (x 1) h1 h2 h3 fun h => hn0 (hrelSep_symm _ _ _ _ h).2.2
      · exact hmk (x 2) (x 1) (x 3) (x 0) h1 h2 h3 fun h =>
          hn0 (hrelSep_symm _ _ _ _ (hrelSep_symm _ _ _ _ h).2.2).1
      · exact hmk (x 3) (x 0) (x 2) (x 1) h1 h2 h3 fun h =>
          hn0 (hrelSep_symm _ _ _ _ (hrelSep_symm _ _ _ _ h).2.2).2.1
      · exact hmk (x 3) (x 1) (x 2) (x 0) h1 h2 h3 fun h =>
          hn0 (hrelSep_symm _ _ _ _ (hrelSep_symm _ _ _ _ (hrelSep_symm _ _ _ _ h).2.2).2.1).1
    obtain ⟨u, hu, hns⟩ := hsep_std
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (isPreservedByAllPermutations_of_not_relSep L hni he₄ hu hns)))))

end PaperLib.Temporal

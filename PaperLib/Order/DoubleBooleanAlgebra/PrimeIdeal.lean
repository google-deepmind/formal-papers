module

public import PaperLib.Order.DoubleBooleanAlgebra.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Concept
public import Mathlib.Order.PrimeIdeal

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Zorn

/-!
# Filters, Ideals, and Kwuida's Prime Ideal Theorem for Double Boolean Algebras

This module develops filter and ideal theory for double Boolean algebras: filters and ideals,
generated filters and ideals via finite meets and joins in `InfSubalgebra D` and `SupSubalgebra D`,
filter and ideal bases, properness, primary filters (`PrimaryFilter D`) and primary ideals
(`PrimaryIdeal D`), their bijective correspondences with prime filters of `InfSubalgebra D` and
prime ideals of `SupSubalgebra D`, Kwuida's Prime Ideal Theorem, extension of proper filters and
ideals to primary ones, and Wille's standard context derivation identities.

## Main declarations

- `DoubleBooleanAlgebra.Filter`, `DoubleBooleanAlgebra.Ideal`: nonempty upward-closed meet-closed
  filters and nonempty downward-closed join-closed ideals on a double Boolean algebra.
- `Filter.generate`, `Ideal.generate`, `Filter.IsBase`, `Ideal.IsBase`, `Filter.IsProper`,
  `Ideal.IsProper`: generated filters and ideals, bases, and properness characterizations.
- `Filter.IsPrimary`, `Ideal.IsPrimary`, `DoubleBooleanAlgebra.PrimaryFilter`,
  `DoubleBooleanAlgebra.PrimaryIdeal`: primary filters and ideals and their bundled types.
- `Filter.toInfPFilter`, `Filter.ofInfPFilter`, `Filter.orderIsoPFilterInf`, `Ideal.toSupIdeal`,
  `Ideal.ofSupIdeal`, `Ideal.orderIsoIdealSup`, `PrimaryFilter.equivPrimePFilterInf`,
  `PrimaryIdeal.equivPrimeIdealSup`: correspondences with Boolean filters and ideals of
  $D_\sqcap$ and $D_\sqcup$ ($\mathcal{F}_{\mathrm{pr}} = \mathcal{F}_{\mathrm{p}}$ and
  $\mathcal{I}_{\mathrm{pr}} = \mathcal{I}_{\mathrm{p}}$).
- `DoubleBooleanAlgebra.exists_primaryFilter_primaryIdeal_disjoint`,
  `Filter.IsProper.exists_le_primaryFilter`, `Ideal.IsProper.exists_le_primaryIdeal`:
  Kwuida's Prime Ideal Theorem and primary filter/ideal extension theorems.
- `PrimaryFilter.basicSet`, `PrimaryIdeal.basicSet`, `DoubleBooleanAlgebra.standardRel`,
  `DoubleBooleanAlgebra.complStandardRel`, `PrimaryFilter.upperPolar_basicSet`,
  `PrimaryIdeal.lowerPolar_basicSet`: Wille's standard context $\mathbb{K}(\mathbf{D})$ and
  its complementary context $\mathbb{K}_{pr}(\mathbf{D})$ together with derivation identities.

## References

* Prosenjit Howlader, Mohua Banerjee, *Topological Representation of Double Boolean Algebras*,
  arXiv:2103.11387 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order.DoubleBooleanAlgebra

open scoped Order.DoubleBooleanAlgebra

/-! ### Filters and ideals on a double Boolean algebra -/

/-- A **filter** in a double Boolean algebra `D` is a nonempty subset closed under `⊓` and upward
closed under Wille's quasi-order `⊑`. -/
structure Filter (D : Type*) [DoubleBooleanAlgebra D] where
  /-- The underlying carrier set. -/
  carrier : Set D
  /-- Nonemptiness of the filter. -/
  nonempty' : carrier.Nonempty
  /-- Closure under binary meet `⊓`. -/
  inf_mem' : ∀ {x y : D}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier
  /-- Upward closure under Wille's quasi-order `⊑`. -/
  mem_of_dbaLE' : ∀ {x y : D}, x ⊑ y → x ∈ carrier → y ∈ carrier

/-- An **ideal** in a double Boolean algebra `D` is a nonempty subset closed under `⊔` and downward
closed under Wille's quasi-order `⊑`. -/
structure Ideal (D : Type*) [DoubleBooleanAlgebra D] where
  /-- The underlying carrier set. -/
  carrier : Set D
  /-- Nonemptiness of the ideal. -/
  nonempty' : carrier.Nonempty
  /-- Closure under binary join `⊔`. -/
  sup_mem' : ∀ {x y : D}, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  /-- Downward closure under Wille's quasi-order `⊑`. -/
  mem_of_dbaLE' : ∀ {x y : D}, x ⊑ y → y ∈ carrier → x ∈ carrier

private structure Dual (α : Type*) where
  val : α

@[instance_reducible]
private def dualDBA {D : Type*} [DoubleBooleanAlgebra D] : DoubleBooleanAlgebra (Dual D) where
  min x y := ⟨x.val ⊔ y.val⟩
  max x y := ⟨x.val ⊓ y.val⟩
  top := ⟨⊥⟩
  bot := ⟨⊤⟩
  neg x := ⟨opp x.val⟩
  opp x := ⟨neg x.val⟩
  inf_self_inf x y := congrArg Dual.mk (sup_self_sup x.val y.val)
  inf_comm x y := congrArg Dual.mk (sup_comm x.val y.val)
  inf_assoc x y z := congrArg Dual.mk (sup_assoc x.val y.val z.val)
  neg_inf_self x := congrArg Dual.mk (opp_sup_self x.val)
  inf_sup_self x y := congrArg Dual.mk (sup_inf_self x.val y.val)
  inf_bSup_distrib x y z := congrArg Dual.mk (sup_bInf_distrib x.val y.val z.val)
  inf_bSup_self x y := congrArg Dual.mk (sup_bInf_self x.val y.val)
  neg_neg_inf x y := congrArg Dual.mk (opp_opp_sup x.val y.val)
  inf_neg_self x := congrArg Dual.mk (sup_opp_self x.val)
  neg_bot := congrArg Dual.mk opp_top
  neg_top := congrArg Dual.mk opp_bot
  sup_self_sup x y := congrArg Dual.mk (inf_self_inf x.val y.val)
  sup_comm x y := congrArg Dual.mk (inf_comm x.val y.val)
  sup_assoc x y z := congrArg Dual.mk (inf_assoc x.val y.val z.val)
  opp_sup_self x := congrArg Dual.mk (neg_inf_self x.val)
  sup_inf_self x y := congrArg Dual.mk (inf_sup_self x.val y.val)
  sup_bInf_distrib x y z := congrArg Dual.mk (inf_bSup_distrib x.val y.val z.val)
  sup_bInf_self x y := congrArg Dual.mk (inf_bSup_self x.val y.val)
  opp_opp_sup x y := congrArg Dual.mk (neg_neg_inf x.val y.val)
  sup_opp_self x := congrArg Dual.mk (inf_neg_self x.val)
  opp_top := congrArg Dual.mk neg_bot
  opp_bot := congrArg Dual.mk neg_top
  inf_self_sup_self x := congrArg Dual.mk (inf_self_sup_self x.val).symm

private theorem dualDBA_le_iff {D : Type*} [DoubleBooleanAlgebra D] (x y : D) :
    @dbaLE (Dual D) dualDBA ⟨x⟩ ⟨y⟩ ↔ y ⊑ x := by
  constructor <;> rintro ⟨h₁, h₂⟩
  · refine ⟨?_, ?_⟩
    · have h := congrArg Dual.val h₂; change x ⊓ y = y ⊓ y at h; rwa [inf_comm] at h
    · have h := congrArg Dual.val h₁; change x ⊔ y = x ⊔ x at h; rwa [sup_comm] at h
  · refine ⟨congrArg Dual.mk ?_, congrArg Dual.mk ?_⟩
    · change x ⊔ y = x ⊔ x; rw [sup_comm, h₂]
    · change x ⊓ y = y ⊓ y; rw [inf_comm, h₁]

namespace Filter

variable {D : Type*} [DoubleBooleanAlgebra D]

instance instSetLike : SetLike (Filter D) D where
  coe F := F.carrier
  coe_injective
    | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h => by cases h; rfl

instance instPartialOrder : PartialOrder (Filter D) := .ofSetLike (Filter D)

@[simp, grind =] theorem coe_mk (s : Set D) (hne hinf hle) :
    ((⟨s, hne, hinf, hle⟩ : Filter D) : Set D) = s := rfl

@[simp, grind =] theorem mem_mk {s : Set D} {hne hinf hle} {x : D} :
    x ∈ (⟨s, hne, hinf, hle⟩ : Filter D) ↔ x ∈ s := Iff.rfl

/-- Two filters coincide iff their underlying sets coincide. -/
@[ext] theorem ext {F₁ F₂ : Filter D} (h : ∀ x : D, x ∈ F₁ ↔ x ∈ F₂) : F₁ = F₂ :=
  SetLike.ext h

protected theorem nonempty (F : Filter D) : (F : Set D).Nonempty := F.nonempty'

theorem inf_mem {F : Filter D} {x y : D} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  F.inf_mem' hx hy

theorem mem_of_dbaLE {F : Filter D} {x y : D} (hxy : x ⊑ y) (hx : x ∈ F) : y ∈ F :=
  F.mem_of_dbaLE' hxy hx

@[simp, grind =] theorem inf_mem_iff {F : Filter D} {x y : D} : x ⊓ y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  ⟨fun h ↦ ⟨F.mem_of_dbaLE (inf_dbaLE_left x y) h, F.mem_of_dbaLE (inf_dbaLE_right x y) h⟩,
   fun ⟨hx, hy⟩ ↦ F.inf_mem hx hy⟩

@[grind =] theorem infPart_mem_iff {F : Filter D} {x : D} : x ⊓ x ∈ F ↔ x ∈ F := by
  rw [inf_mem_iff, and_self]

@[simp] theorem top_mem (F : Filter D) : (⊤ : D) ∈ F := by
  obtain ⟨b, hb⟩ := F.nonempty
  exact F.mem_of_dbaLE (dbaLE_top b) hb

theorem neg_bot_mem (F : Filter D) : neg (⊥ : D) ∈ F := by
  rw [neg_bot]
  exact F.inf_mem F.top_mem F.top_mem

/-- A subset `F₀ ⊆ D` is a **base** for a filter `F` if `F = {y | ∃ x ∈ F₀, x ⊑ y}`. -/
def IsBase (F₀ : Set D) (F : Filter D) : Prop :=
  (F : Set D) = { y : D | ∃ x ∈ F₀, x ⊑ y }

theorem isBase_def (F₀ : Set D) (F : Filter D) :
    IsBase F₀ F ↔ (F : Set D) = { y : D | ∃ x ∈ F₀, x ⊑ y } := Iff.rfl

/-- A filter `F` is **proper** if `(F : Set D) ≠ Set.univ`. -/
@[mk_iff]
class IsProper (F : Filter D) : Prop where
  /-- The filter does not cover all of `D`. -/
  ne_univ : (F : Set D) ≠ Set.univ

theorem isProper_of_notMem {F : Filter D} {x : D} (hx : x ∉ F) : F.IsProper :=
  ⟨fun h ↦ hx (by rw [← SetLike.mem_coe, h]; trivial)⟩

theorem isProper_iff_bot_notMem {F : Filter D} : F.IsProper ↔ (⊥ : D) ∉ F :=
  ⟨fun h hbot ↦ h.ne_univ (Set.eq_univ_of_forall fun x ↦ F.mem_of_dbaLE (bot_dbaLE x) hbot),
   isProper_of_notMem⟩

theorem IsProper.bot_notMem {F : Filter D} (hF : F.IsProper) : (⊥ : D) ∉ F :=
  isProper_iff_bot_notMem.mp hF

/-- A filter `F` is **primary** if it is proper and for every `x : D`, either `x ∈ F` or
`neg x ∈ F`. -/
@[mk_iff]
class IsPrimary (F : Filter D) : Prop extends F.IsProper where
  /-- For every `x`, either `x` or `neg x` lies in `F`. -/
  mem_or_neg_mem : ∀ x : D, x ∈ F ∨ neg x ∈ F

theorem IsPrimary.neg_mem_iff {F : Filter D} (hF : F.IsPrimary) {x : D} :
    neg x ∈ F ↔ x ∉ F :=
  ⟨fun hnx hx ↦ hF.toIsProper.bot_notMem (inf_neg_self x ▸ F.inf_mem hx hnx),
   (hF.mem_or_neg_mem x).resolve_left⟩

/-- The filter generated by a subset `X ⊆ D`. -/
def generate (X : Set D) : Filter D where
  carrier := { x : D | ∃ s : Finset D, ↑s ⊆ X ∧ (s.inf toInfSubalgebra).val ⊑ x }
  nonempty' := ⟨⊤, ∅, by simp, dbaLE_top _⟩
  inf_mem' {x y} := by
    classical
    rintro ⟨sx, hsx, hx⟩ ⟨sy, hsy, hy⟩
    refine ⟨sx ∪ sy, by simp [hsx, hsy], ?_⟩
    have hinfs : ((sx ∪ sy).inf toInfSubalgebra).val =
        (sx.inf toInfSubalgebra).val ⊓ (sy.inf toInfSubalgebra).val := by
      rw [Finset.inf_union]; rfl
    rw [hinfs]
    exact inf_dbaLE_inf hx hy
  mem_of_dbaLE' {x y} hxy := by
    rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, dbaLE_trans hx hxy⟩

theorem generate_def (X : Set D) :
    (generate X : Set D) =
      { x : D | ∃ s : Finset D, ↑s ⊆ X ∧ (s.inf toInfSubalgebra).val ⊑ x } :=
  rfl

theorem mem_generate_iff {X : Set D} {x : D} :
    x ∈ generate X ↔ ∃ s : Finset D, ↑s ⊆ X ∧ (s.inf toInfSubalgebra).val ⊑ x :=
  Iff.rfl

theorem subset_generate (X : Set D) : X ⊆ generate X := by
  intro a ha
  refine ⟨{a}, by simpa using ha, ?_⟩
  rw [Finset.inf_singleton]
  exact inf_dbaLE_left a a

theorem generate_le_iff {X : Set D} {F : Filter D} : generate X ≤ F ↔ X ⊆ F := by
  refine ⟨fun h x hx ↦ h (subset_generate X hx), fun h x hx ↦ ?_⟩
  rcases hx with ⟨s, hs, hsx⟩
  refine F.mem_of_dbaLE hsx ?_
  clear x hsx
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.inf_empty, InfSubalgebra.coe_top]
    exact F.inf_mem F.top_mem F.top_mem
  | cons a s ha ih =>
    rw [Finset.inf_cons, InfSubalgebra.coe_inf, toInfSubalgebra_coe]
    have haX : a ∈ X := hs (by simp)
    have hsX : (↑s : Set D) ⊆ X := Set.Subset.trans (by simp) hs
    exact F.inf_mem (F.inf_mem (h haX) (h haX)) (ih hsX)

/-- Finite nonempty meet formula for `Filter.generate X` when `X.Nonempty`. -/
theorem mem_generate_iff_nonempty {X : Set D} (hX : X.Nonempty) {x : D} :
    x ∈ generate X ↔ ∃ n : ℕ, ∃ a : Fin (n + 1) → D, (∀ i, a i ∈ X) ∧
      ((Finset.univ : Finset (Fin (n + 1))).inf (fun i ↦ toInfSubalgebra (a i))).val ⊑ x := by
  constructor
  · rintro ⟨s, hs, hx⟩
    by_cases hne : s.Nonempty
    · classical
      let n := s.card - 1
      have hcard : s.card = n + 1 := (Nat.sub_add_cancel hne.card_pos).symm
      let e := s.equivFinOfCardEq hcard
      refine ⟨n, fun i ↦ (e.symm i).val, fun i ↦ hs (e.symm i).property, ?_⟩
      have hinf :
          (Finset.univ.inf fun i ↦ toInfSubalgebra (e.symm i).val) = s.inf toInfSubalgebra := by
        refine le_antisymm ?_ ?_
        · refine Finset.le_inf fun b hb ↦ ?_
          simpa using Finset.inf_le
            (f := fun i ↦ toInfSubalgebra (e.symm i).val) (Finset.mem_univ (e ⟨b, hb⟩))
        · refine Finset.le_inf fun i _ ↦ Finset.inf_le (e.symm i).property
      rwa [hinf]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      obtain ⟨a₀, ha₀⟩ := hX
      refine ⟨0, fun _ ↦ a₀, fun _ ↦ ha₀, dbaLE_trans ?_ hx⟩
      change (Finset.univ.inf fun _ : Fin 1 ↦ toInfSubalgebra a₀).val ⊑ (⊤ ⊓ ⊤)
      exact (InfSubalgebra.le_iff_dbaLE _ _).mp (le_top : _ ≤ (⊤ : InfSubalgebra D))
  · rintro ⟨n, a, haX, hax⟩
    classical
    refine ⟨Finset.image a Finset.univ, fun y hy ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact haX i
    · rw [Finset.inf_image]
      exact hax

/-- Explicit formula for `Filter.generate ∅`: `{x | neg ⊥ ⊑ x}`. -/
theorem generate_empty : (generate (∅ : Set D) : Set D) = { x : D | neg ⊥ ⊑ x } := by
  ext x
  simp only [SetLike.mem_coe, mem_generate_iff, Set.subset_empty_iff, Finset.coe_eq_empty,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨∅, rfl, by simpa [InfSubalgebra.coe_top_eq_neg_bot] using h⟩⟩
  rintro ⟨s, rfl, h⟩
  simpa [InfSubalgebra.coe_top_eq_neg_bot] using h

/-- Explicit formula for the principal filter `Filter.generate {a}`: `{y | a ⊓ a ⊑ y}`. -/
theorem generate_singleton (a : D) :
    (generate ({a} : Set D) : Set D) = { y : D | a ⊓ a ⊑ y } := by
  ext y
  simp only [SetLike.mem_coe, mem_generate_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨{a}, by simp, by simpa using h⟩⟩
  rintro ⟨s, hs, h⟩
  by_cases hne : s.Nonempty
  · obtain ⟨b, hb⟩ := hne
    have hseq : s = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs hb ▸ hb, fun c hc ↦ hs hc⟩
    subst hseq
    simpa using h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [Finset.inf_empty] at h
    exact dbaLE_trans ((InfSubalgebra.le_iff_dbaLE _ _).mp (le_top : toInfSubalgebra a ≤ ⊤)) h

/-- Explicit formula for `Filter.generate (insert a F)`: `{z | ∃ f ∈ F, f ⊓ a ⊑ z}`. -/
theorem mem_generate_insert_iff {F : Filter D} {a z : D} :
    z ∈ generate (insert a (F : Set D)) ↔ ∃ f ∈ F, f ⊓ a ⊑ z := by
  classical
  refine ⟨fun ⟨s, hs, hsz⟩ ↦ ?_, fun ⟨f, hf, hfaz⟩ ↦ ?_⟩
  · let s' : Finset D := s.erase a
    have hs' : (↑s' : Set D) ⊆ F := fun b hb ↦ by
      have h1 := Finset.mem_erase.mp hb
      exact (hs h1.2).resolve_left h1.1
    have hf : (s'.inf toInfSubalgebra).val ∈ F :=
      (generate_le_iff.mpr hs') ⟨s', Set.Subset.rfl, dbaLE_refl _⟩
    refine ⟨(s'.inf toInfSubalgebra).val, hf, dbaLE_trans ?_ hsz⟩
    by_cases ha : a ∈ s
    · have hs_eq : s = insert a s' := (Finset.insert_erase ha).symm
      have heq : (s.inf toInfSubalgebra).val = (s'.inf toInfSubalgebra).val ⊓ a := by
        rw [hs_eq, Finset.inf_insert, InfSubalgebra.coe_inf, toInfSubalgebra_coe, inf_self_inf,
          inf_comm]
      rw [heq]
      exact dbaLE_refl _
    · have hs_eq : s' = s := Finset.erase_eq_of_notMem ha
      rw [hs_eq]
      exact inf_dbaLE_left _ _
  · exact (generate (insert a (F : Set D))).mem_of_dbaLE hfaz <|
      (generate (insert a (F : Set D))).inf_mem
        (subset_generate _ (Set.mem_insert_of_mem a hf))
        (subset_generate _ (Set.mem_insert a _))

end Filter

namespace Ideal

variable {D : Type*} [DoubleBooleanAlgebra D]

instance instSetLike : SetLike (Ideal D) D where
  coe I := I.carrier
  coe_injective
    | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h => by cases h; rfl

instance instPartialOrder : PartialOrder (Ideal D) := .ofSetLike (Ideal D)

@[simp, grind =] theorem coe_mk (s : Set D) (hne hsup hle) :
    ((⟨s, hne, hsup, hle⟩ : Ideal D) : Set D) = s := rfl

@[simp, grind =] theorem mem_mk {s : Set D} {hne hsup hle} {x : D} :
    x ∈ (⟨s, hne, hsup, hle⟩ : Ideal D) ↔ x ∈ s := Iff.rfl

/-- Two ideals coincide iff their underlying sets coincide. -/
@[ext] theorem ext {I₁ I₂ : Ideal D} (h : ∀ x : D, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

protected theorem nonempty (I : Ideal D) : (I : Set D).Nonempty := I.nonempty'

theorem sup_mem {I : Ideal D} {x y : D} (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I :=
  I.sup_mem' hx hy

theorem mem_of_dbaLE {I : Ideal D} {x y : D} (hxy : x ⊑ y) (hy : y ∈ I) : x ∈ I :=
  I.mem_of_dbaLE' hxy hy

private def toDualFilter (I : Ideal D) : @Filter (Dual D) dualDBA :=
  let _ : DoubleBooleanAlgebra (Dual D) := dualDBA
  { carrier := Dual.val ⁻¹' I.carrier
    nonempty' := let ⟨x, hx⟩ := I.nonempty; ⟨⟨x⟩, hx⟩
    inf_mem' {_x _y} hx hy := I.sup_mem hx hy
    mem_of_dbaLE' {_x _y} hxy hy := I.mem_of_dbaLE ((dualDBA_le_iff _x.val _y.val).mp hxy) hy }

@[simp, grind =] theorem sup_mem_iff {I : Ideal D} {x y : D} : x ⊔ y ∈ I ↔ x ∈ I ∧ y ∈ I :=
  @Filter.inf_mem_iff (Dual D) dualDBA (toDualFilter I) ⟨x⟩ ⟨y⟩

@[grind =] theorem supPart_mem_iff {I : Ideal D} {x : D} : x ⊔ x ∈ I ↔ x ∈ I := by
  rw [sup_mem_iff, and_self]

@[simp] theorem bot_mem (I : Ideal D) : (⊥ : D) ∈ I :=
  @Filter.top_mem (Dual D) dualDBA (toDualFilter I)

theorem opp_top_mem (I : Ideal D) : opp (⊤ : D) ∈ I :=
  @Filter.neg_bot_mem (Dual D) dualDBA (toDualFilter I)

/-- A subset `I₀ ⊆ D` is a **base** for an ideal `I` if `I = {y | ∃ x ∈ I₀, y ⊑ x}`. -/
def IsBase (I₀ : Set D) (I : Ideal D) : Prop :=
  (I : Set D) = { y : D | ∃ x ∈ I₀, y ⊑ x }

theorem isBase_def (I₀ : Set D) (I : Ideal D) :
    IsBase I₀ I ↔ (I : Set D) = { y : D | ∃ x ∈ I₀, y ⊑ x } := Iff.rfl

/-- An ideal `I` is **proper** if `(I : Set D) ≠ Set.univ`. -/
@[mk_iff]
class IsProper (I : Ideal D) : Prop where
  /-- The ideal does not cover all of `D`. -/
  ne_univ : (I : Set D) ≠ Set.univ

theorem isProper_of_notMem {I : Ideal D} {x : D} (hx : x ∉ I) : I.IsProper :=
  ⟨fun h ↦ hx (by rw [← SetLike.mem_coe, h]; trivial)⟩

theorem isProper_iff_top_notMem {I : Ideal D} : I.IsProper ↔ (⊤ : D) ∉ I :=
  ⟨fun h htop ↦ h.ne_univ (Set.eq_univ_of_forall fun x ↦ I.mem_of_dbaLE (dbaLE_top x) htop),
   isProper_of_notMem⟩

theorem IsProper.top_notMem {I : Ideal D} (hI : I.IsProper) : (⊤ : D) ∉ I :=
  isProper_iff_top_notMem.mp hI

/-- An ideal `I` is **primary** if it is proper and for every `x : D`, either `x ∈ I` or
`opp x ∈ I`. -/
@[mk_iff]
class IsPrimary (I : Ideal D) : Prop extends I.IsProper where
  /-- For every `x`, either `x` or `opp x` lies in `I`. -/
  mem_or_opp_mem : ∀ x : D, x ∈ I ∨ opp x ∈ I

theorem IsPrimary.opp_mem_iff {I : Ideal D} (hI : I.IsPrimary) {x : D} :
    opp x ∈ I ↔ x ∉ I :=
  ⟨fun hox hx ↦ hI.toIsProper.top_notMem (sup_opp_self x ▸ I.sup_mem hx hox),
   (hI.mem_or_opp_mem x).resolve_left⟩

/-- The ideal generated by a subset `X ⊆ D`. -/
def generate (X : Set D) : Ideal D where
  carrier := { x : D | ∃ s : Finset D, ↑s ⊆ X ∧ x ⊑ (s.sup toSupSubalgebra).val }
  nonempty' := ⟨⊥, ∅, by simp, bot_dbaLE _⟩
  sup_mem' {x y} := by
    classical
    rintro ⟨sx, hsx, hx⟩ ⟨sy, hsy, hy⟩
    refine ⟨sx ∪ sy, by simp [hsx, hsy], ?_⟩
    have hsups : ((sx ∪ sy).sup toSupSubalgebra).val =
        (sx.sup toSupSubalgebra).val ⊔ (sy.sup toSupSubalgebra).val := by
      rw [Finset.sup_union]; rfl
    rw [hsups]
    exact sup_dbaLE_sup hx hy
  mem_of_dbaLE' {x y} hxy := by
    rintro ⟨s, hs, hy⟩
    exact ⟨s, hs, dbaLE_trans hxy hy⟩

theorem generate_def (X : Set D) :
    (generate X : Set D) =
      { x : D | ∃ s : Finset D, ↑s ⊆ X ∧ x ⊑ (s.sup toSupSubalgebra).val } :=
  rfl

theorem mem_generate_iff {X : Set D} {x : D} :
    x ∈ generate X ↔ ∃ s : Finset D, ↑s ⊆ X ∧ x ⊑ (s.sup toSupSubalgebra).val :=
  Iff.rfl

theorem subset_generate (X : Set D) : X ⊆ generate X := by
  intro a ha
  refine ⟨{a}, by simpa using ha, ?_⟩
  rw [Finset.sup_singleton]
  exact dbaLE_sup_left a a

theorem generate_le_iff {X : Set D} {I : Ideal D} : generate X ≤ I ↔ X ⊆ I := by
  refine ⟨fun h x hx ↦ h (subset_generate X hx), fun h x hx ↦ ?_⟩
  rcases hx with ⟨s, hs, hsx⟩
  refine I.mem_of_dbaLE hsx ?_
  clear x hsx
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sup_empty, SupSubalgebra.coe_bot]
    exact I.sup_mem I.bot_mem I.bot_mem
  | cons a s ha ih =>
    rw [Finset.sup_cons, SupSubalgebra.coe_sup, toSupSubalgebra_coe]
    have haX : a ∈ X := hs (by simp)
    have hsX : (↑s : Set D) ⊆ X := Set.Subset.trans (by simp) hs
    exact I.sup_mem (I.sup_mem (h haX) (h haX)) (ih hsX)

/-- Finite nonempty join formula for `Ideal.generate X` when `X.Nonempty`. -/
theorem mem_generate_iff_nonempty {X : Set D} (hX : X.Nonempty) {x : D} :
    x ∈ generate X ↔ ∃ n : ℕ, ∃ a : Fin (n + 1) → D, (∀ i, a i ∈ X) ∧
      x ⊑ ((Finset.univ : Finset (Fin (n + 1))).sup (fun i ↦ toSupSubalgebra (a i))).val := by
  constructor
  · rintro ⟨s, hs, hx⟩
    by_cases hne : s.Nonempty
    · classical
      let n := s.card - 1
      have hcard : s.card = n + 1 := (Nat.sub_add_cancel hne.card_pos).symm
      let e := s.equivFinOfCardEq hcard
      refine ⟨n, fun i ↦ (e.symm i).val, fun i ↦ hs (e.symm i).property, ?_⟩
      have hsup :
          (Finset.univ.sup fun i ↦ toSupSubalgebra (e.symm i).val) = s.sup toSupSubalgebra := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun i _ ↦ Finset.le_sup (e.symm i).property
        · refine Finset.sup_le fun b hb ↦ ?_
          simpa using Finset.le_sup
            (f := fun i ↦ toSupSubalgebra (e.symm i).val) (Finset.mem_univ (e ⟨b, hb⟩))
      rwa [hsup]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      obtain ⟨a₀, ha₀⟩ := hX
      refine ⟨0, fun _ ↦ a₀, fun _ ↦ ha₀, dbaLE_trans hx ?_⟩
      change (⊥ ⊔ ⊥) ⊑ (Finset.univ.sup fun _ : Fin 1 ↦ toSupSubalgebra a₀).val
      exact (SupSubalgebra.le_iff_dbaLE _ _).mp (bot_le : (⊥ : SupSubalgebra D) ≤ _)
  · rintro ⟨n, a, haX, hax⟩
    classical
    refine ⟨Finset.image a Finset.univ, fun y hy ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact haX i
    · rw [Finset.sup_image]
      exact hax

/-- Explicit formula for `Ideal.generate ∅`: `{x | x ⊑ opp ⊤}`. -/
theorem generate_empty : (generate (∅ : Set D) : Set D) = { x : D | x ⊑ opp ⊤ } := by
  ext x
  simp only [SetLike.mem_coe, mem_generate_iff, Set.subset_empty_iff, Finset.coe_eq_empty,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨∅, rfl, by simpa [SupSubalgebra.coe_bot_eq_opp_top] using h⟩⟩
  rintro ⟨s, rfl, h⟩
  simpa [SupSubalgebra.coe_bot_eq_opp_top] using h

/-- Explicit formula for the principal ideal `Ideal.generate {a}`: `{y | y ⊑ a ⊔ a}`. -/
theorem generate_singleton (a : D) :
    (generate ({a} : Set D) : Set D) = { y : D | y ⊑ a ⊔ a } := by
  ext y
  simp only [SetLike.mem_coe, mem_generate_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨{a}, by simp, by simpa using h⟩⟩
  rintro ⟨s, hs, h⟩
  by_cases hne : s.Nonempty
  · obtain ⟨b, hb⟩ := hne
    have hseq : s = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs hb ▸ hb, fun c hc ↦ hs hc⟩
    subst hseq
    simpa using h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [Finset.sup_empty] at h
    exact dbaLE_trans h ((SupSubalgebra.le_iff_dbaLE _ _).mp (bot_le : ⊥ ≤ toSupSubalgebra a))

/-- Explicit formula for `Ideal.generate (insert a I)`: `{z | ∃ j ∈ I, z ⊑ j ⊔ a}`. -/
theorem mem_generate_insert_iff {I : Ideal D} {a z : D} :
    z ∈ generate (insert a (I : Set D)) ↔ ∃ j ∈ I, z ⊑ j ⊔ a := by
  classical
  refine ⟨fun ⟨s, hs, hzs⟩ ↦ ?_, fun ⟨j, hj, hzja⟩ ↦ ?_⟩
  · let s' : Finset D := s.erase a
    have hs' : (↑s' : Set D) ⊆ I := fun b hb ↦ by
      have h1 := Finset.mem_erase.mp hb
      exact (hs h1.2).resolve_left h1.1
    have hj : (s'.sup toSupSubalgebra).val ∈ I :=
      (generate_le_iff.mpr hs') ⟨s', Set.Subset.rfl, dbaLE_refl _⟩
    refine ⟨(s'.sup toSupSubalgebra).val, hj, dbaLE_trans hzs ?_⟩
    by_cases ha : a ∈ s
    · have hs_eq : s = insert a s' := (Finset.insert_erase ha).symm
      have heq : (s.sup toSupSubalgebra).val = (s'.sup toSupSubalgebra).val ⊔ a := by
        rw [hs_eq, Finset.sup_insert, SupSubalgebra.coe_sup, toSupSubalgebra_coe, sup_self_sup,
          sup_comm]
      rw [heq]
      exact dbaLE_refl _
    · have hs_eq : s' = s := Finset.erase_eq_of_notMem ha
      rw [hs_eq]
      exact dbaLE_sup_left _ _
  · exact (generate (insert a (I : Set D))).mem_of_dbaLE hzja <|
      (generate (insert a (I : Set D))).sup_mem
        (subset_generate _ (Set.mem_insert_of_mem a hj))
        (subset_generate _ (Set.mem_insert a _))

end Ideal

/-! ### Derived Boolean operation inequalities -/

section DerivedOrder

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Lower bound for derived Boolean join: $x \sqcap y \sqsubseteq x \vee y$. -/
theorem inf_dbaLE_bSup (x y : D) : x ⊓ y ⊑ bSup x y := by
  have h := (InfSubalgebra.le_iff_dbaLE (toInfSubalgebra x ⊓ toInfSubalgebra y)
    (toInfSubalgebra x ⊔ toInfSubalgebra y)).mp inf_le_sup
  simpa only [InfSubalgebra.coe_inf, InfSubalgebra.coe_sup, toInfSubalgebra_coe,
    inf_self_inf, inf_inf_self, bSup_def, neg_inf_self] using h

/-- Upper bound for derived Boolean join: $x \vee y \sqsubseteq x \sqcup y$. -/
theorem bSup_dbaLE_sup (x y : D) : bSup x y ⊑ x ⊔ y := by
  have hx : toInfSubalgebra x ≤ toInfSubalgebra (x ⊔ y) :=
    ((dbaLE_iff_infPart_and_supPart x (x ⊔ y)).mp (dbaLE_sup_left x y)).1
  have hy : toInfSubalgebra y ≤ toInfSubalgebra (x ⊔ y) :=
    ((dbaLE_iff_infPart_and_supPart y (x ⊔ y)).mp (dbaLE_sup_right x y)).1
  have h := (InfSubalgebra.le_iff_dbaLE (toInfSubalgebra x ⊔ toInfSubalgebra y)
    (toInfSubalgebra (x ⊔ y))).mp (sup_le hx hy)
  simp only [InfSubalgebra.coe_sup, toInfSubalgebra_coe, bSup_def, neg_inf_self] at h
  exact dbaLE_trans h (inf_dbaLE_left (x ⊔ y) (x ⊔ y))

/-- Lower bound for derived Boolean meet: $x \sqcap y \sqsubseteq x \wedge y$. -/
theorem inf_dbaLE_bInf (x y : D) : x ⊓ y ⊑ bInf x y :=
  (dualDBA_le_iff (bInf x y) (x ⊓ y)).mp
    (@bSup_dbaLE_sup (Dual D) dualDBA ⟨x⟩ ⟨y⟩)

/-- Upper bound for derived Boolean meet: $x \wedge y \sqsubseteq x \sqcup y$. -/
theorem bInf_dbaLE_sup (x y : D) : bInf x y ⊑ x ⊔ y :=
  (dualDBA_le_iff (x ⊔ y) (bInf x y)).mp
    (@inf_dbaLE_bSup (Dual D) dualDBA ⟨x⟩ ⟨y⟩)

end DerivedOrder

/-! ### Correspondence with Boolean filters and ideals of $D_\sqcap$ and $D_\sqcup$ -/

section BooleanCorrespondence

variable {D : Type*} [DoubleBooleanAlgebra D]

private lemma orderPFilter_isProper_iff {B : Type*} [BooleanAlgebra B] (P : Order.PFilter B) :
    (P : Set B) ≠ Set.univ ↔ (⊥ : B) ∉ P := by
  refine ⟨fun h hbot ↦ h (Set.eq_univ_of_forall fun a ↦ P.mem_of_le bot_le hbot),
    fun hbot huniv ↦ hbot (by rw [← SetLike.mem_coe, huniv]; trivial)⟩

private lemma orderPFilter_isPrime_iff {B : Type*} [BooleanAlgebra B] (P : Order.PFilter B) :
    P.IsPrime ↔ (P : Set B) ≠ Set.univ ∧ ∀ a : B, a ∈ P ∨ aᶜ ∈ P := by
  refine ⟨fun hP ↦ ⟨Set.nonempty_compl.mp hP.compl_ideal.Nonempty, fun a ↦ ?_⟩,
    fun ⟨hprop, hor⟩ ↦ ⟨⟨fun _ _ hxy hy hx ↦ hy (P.mem_of_le hxy hx),
      Set.nonempty_compl.mpr hprop, fun x hx y hy ↦ ?_⟩⟩⟩
  · by_contra hcon
    rw [not_or] at hcon
    have htop : (⊤ : B) ∈ (P : Set B)ᶜ := by
      rw [← sup_compl_eq_top (x := a)]
      exact hP.compl_ideal.toIdeal.sup_mem hcon.1 hcon.2
    obtain ⟨p, hp⟩ := P.nonempty
    exact htop (P.mem_of_le le_top hp)
  · rcases hor x with hxP | hxcP
    · exact False.elim (hx hxP)
    · rcases hor y with hyP | hycP
      · exact False.elim (hy hyP)
      · refine ⟨x ⊔ y, fun hxyP ↦ ?_, le_sup_left, le_sup_right⟩
        have hbot : (⊥ : B) ∈ P := by
          have hc : (x ⊔ y)ᶜ ∈ P := by rw [compl_sup]; exact P.inf_mem hxcP hycP
          simpa only [inf_compl_eq_bot] using P.inf_mem hxyP hc
        exact (orderPFilter_isProper_iff P).mp hprop hbot

private lemma orderIdeal_isProper_iff {B : Type*} [BooleanAlgebra B] (I : Order.Ideal B) :
    I.IsProper ↔ (⊤ : B) ∉ I :=
  Order.Ideal.isProper_iff_top_notMem

namespace Filter

/-- Restriction $F \cap D_\sqcap$ of a dBa filter `F` to an order filter of `InfSubalgebra D`. -/
def toInfPFilter (F : Filter D) : Order.PFilter (InfSubalgebra D) :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := { a : InfSubalgebra D | a.val ∈ F })
      ⟨⊤, by
        change (⊤ : InfSubalgebra D).val ∈ F
        rw [InfSubalgebra.coe_top_eq_neg_bot]
        exact F.neg_bot_mem⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, F.inf_mem ha hb, inf_le_left, inf_le_right⟩)
      (fun {a b} hab ha ↦ F.mem_of_dbaLE ((InfSubalgebra.le_iff_dbaLE a b).mp hab) ha)

@[simp, grind =] theorem mem_toInfPFilter {F : Filter D} {a : InfSubalgebra D} :
    a ∈ F.toInfPFilter ↔ a.val ∈ F := Iff.rfl

/-- Restriction $F \cap D_\sqcup$ of a dBa filter `F` to an order filter of `SupSubalgebra D`. -/
def toSupPFilter (F : Filter D) : Order.PFilter (SupSubalgebra D) :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := { a : SupSubalgebra D | a.val ∈ F })
      ⟨⊤, F.top_mem⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, F.mem_of_dbaLE (inf_dbaLE_bInf a.val b.val) (F.inf_mem ha hb),
        inf_le_left, inf_le_right⟩)
      (fun {a b} hab ha ↦ F.mem_of_dbaLE ((SupSubalgebra.le_iff_dbaLE a b).mp hab) ha)

@[simp, grind =] theorem mem_toSupPFilter {F : Filter D} {a : SupSubalgebra D} :
    a ∈ F.toSupPFilter ↔ a.val ∈ F := Iff.rfl

/-- $F \cap D_\sqcap$ is a base for the filter `F`. -/
theorem isBase_toInfPFilter (F : Filter D) :
    F.IsBase (Subtype.val '' (F.toInfPFilter : Set (InfSubalgebra D))) := by
  ext y
  refine ⟨fun hy ↦ ⟨y ⊓ y, ⟨toInfSubalgebra y, infPart_mem_iff.mpr hy, rfl⟩,
    inf_dbaLE_left y y⟩, ?_⟩
  rintro ⟨_, ⟨a, ha, rfl⟩, hay⟩
  exact F.mem_of_dbaLE hay ha

/-- A filter `F` is proper iff its restriction `F.toInfPFilter` to $D_\sqcap$ is proper. -/
theorem isProper_toInfPFilter_iff {F : Filter D} :
    (F.toInfPFilter : Set (InfSubalgebra D)) ≠ Set.univ ↔ F.IsProper := by
  rw [orderPFilter_isProper_iff, isProper_iff_bot_notMem, mem_toInfPFilter, InfSubalgebra.coe_bot]

/-- Extension of an order filter `F₀` of `InfSubalgebra D` to a filter of `D` with base `F₀`. -/
def ofInfPFilter (F₀ : Order.PFilter (InfSubalgebra D)) : Filter D where
  carrier := { y : D | ∃ x ∈ F₀, x.val ⊑ y }
  nonempty' := ⟨⊤, ⊤, F₀.top_mem, dbaLE_top _⟩
  inf_mem' {y₁ y₂} := by
    rintro ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
    exact ⟨x₁ ⊓ x₂, F₀.inf_mem hx₁ hx₂, inf_dbaLE_inf h₁ h₂⟩
  mem_of_dbaLE' {y₁ y₂} hxy := by
    rintro ⟨x, hx, hx₁⟩
    exact ⟨x, hx, dbaLE_trans hx₁ hxy⟩

@[simp, grind =] theorem mem_ofInfPFilter {F₀ : Order.PFilter (InfSubalgebra D)} {y : D} :
    y ∈ ofInfPFilter F₀ ↔ ∃ x ∈ F₀, x.val ⊑ y := Iff.rfl

/-- Recovering `F₀` from `ofInfPFilter F₀` by restriction to $D_\sqcap$. -/
@[simp, grind =] theorem toInfPFilter_ofInfPFilter (F₀ : Order.PFilter (InfSubalgebra D)) :
    (ofInfPFilter F₀).toInfPFilter = F₀ := by
  ext a
  refine ⟨?_, fun ha ↦ ⟨a, ha, dbaLE_refl _⟩⟩
  rintro ⟨x, hx, hxa⟩
  exact F₀.mem_of_le ((InfSubalgebra.le_iff_dbaLE _ _).mpr hxa) hx

/-- Reconstructing a dBa filter `F` from `F.toInfPFilter`. -/
@[simp, grind =] theorem ofInfPFilter_toInfPFilter (F : Filter D) :
    ofInfPFilter F.toInfPFilter = F := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ F.mem_of_dbaLE hxy hx,
    fun hy ↦ ⟨toInfSubalgebra y, infPart_mem_iff.mpr hy, inf_dbaLE_left y y⟩⟩

/-- Every order filter `F₀` of $D_\sqcap$ is a base for `ofInfPFilter F₀`. -/
theorem isBase_ofInfPFilter (F₀ : Order.PFilter (InfSubalgebra D)) :
    (ofInfPFilter F₀).IsBase (Subtype.val '' (F₀ : Set (InfSubalgebra D))) := by
  ext y
  simp only [SetLike.mem_coe, mem_ofInfPFilter, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.val, ⟨x, hx, rfl⟩, hxy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

variable (D) in
/-- Order isomorphism between dBa filters of `D` and Boolean order filters of `InfSubalgebra D`. -/
def orderIsoPFilterInf : Filter D ≃o Order.PFilter (InfSubalgebra D) where
  toFun := toInfPFilter
  invFun := ofInfPFilter
  left_inv := ofInfPFilter_toInfPFilter
  right_inv := toInfPFilter_ofInfPFilter
  map_rel_iff' {F₁ F₂} := by
    refine ⟨fun h y hy ↦ ?_, fun h a ha ↦ h ha⟩
    have hy' : toInfSubalgebra y ∈ F₂.toInfPFilter := h (infPart_mem_iff.mpr hy)
    exact F₂.mem_of_dbaLE (inf_dbaLE_left y y) hy'

@[simp, grind =] theorem orderIsoPFilterInf_apply (F : Filter D) :
    orderIsoPFilterInf D F = F.toInfPFilter := rfl

@[simp, grind =] theorem orderIsoPFilterInf_symm_apply (F₀ : Order.PFilter (InfSubalgebra D)) :
    (orderIsoPFilterInf D).symm F₀ = ofInfPFilter F₀ := rfl

end Filter

namespace Ideal

/-- Restriction $I \cap D_\sqcup$ of a dBa ideal `I` to an order ideal of `SupSubalgebra D`. -/
def toSupIdeal (I : Ideal D) : Order.Ideal (SupSubalgebra D) where
  carrier := { a : SupSubalgebra D | a.val ∈ I }
  lower' {a b} hab ha := I.mem_of_dbaLE ((SupSubalgebra.le_iff_dbaLE b a).mp hab) ha
  nonempty' := ⟨⊥, by
    change (⊥ : SupSubalgebra D).val ∈ I
    rw [SupSubalgebra.coe_bot_eq_opp_top]
    exact I.opp_top_mem⟩
  directed' {_a} ha {_b} hb := ⟨_a ⊔ _b, I.sup_mem ha hb, le_sup_left, le_sup_right⟩

@[simp, grind =] theorem mem_toSupIdeal {I : Ideal D} {a : SupSubalgebra D} :
    a ∈ I.toSupIdeal ↔ a.val ∈ I := Iff.rfl

/-- Restriction $I \cap D_\sqcap$ of a dBa ideal `I` to an order ideal of `InfSubalgebra D`. -/
def toInfIdeal (I : Ideal D) : Order.Ideal (InfSubalgebra D) where
  carrier := { a : InfSubalgebra D | a.val ∈ I }
  lower' {a b} hab ha := I.mem_of_dbaLE ((InfSubalgebra.le_iff_dbaLE b a).mp hab) ha
  nonempty' := ⟨⊥, I.bot_mem⟩
  directed' {_a} ha {_b} hb :=
    ⟨_a ⊔ _b, I.mem_of_dbaLE (bSup_dbaLE_sup _a.val _b.val) (I.sup_mem ha hb),
      le_sup_left, le_sup_right⟩

@[simp, grind =] theorem mem_toInfIdeal {I : Ideal D} {a : InfSubalgebra D} :
    a ∈ I.toInfIdeal ↔ a.val ∈ I := Iff.rfl

/-- $I \cap D_\sqcup$ is a base for the ideal `I`. -/
theorem isBase_toSupIdeal (I : Ideal D) :
    I.IsBase (Subtype.val '' (I.toSupIdeal : Set (SupSubalgebra D))) := by
  ext y
  refine ⟨fun hy ↦ ⟨y ⊔ y, ⟨toSupSubalgebra y, supPart_mem_iff.mpr hy, rfl⟩,
    dbaLE_sup_left y y⟩, ?_⟩
  rintro ⟨_, ⟨a, ha, rfl⟩, hya⟩
  exact I.mem_of_dbaLE hya ha

/-- An ideal `I` is proper iff its restriction `I.toSupIdeal` to $D_\sqcup$ is proper. -/
theorem isProper_toSupIdeal_iff {I : Ideal D} : I.toSupIdeal.IsProper ↔ I.IsProper := by
  rw [orderIdeal_isProper_iff, isProper_iff_top_notMem, mem_toSupIdeal, SupSubalgebra.coe_top]

/-- Extension of an order ideal `I₀` of `SupSubalgebra D` to an ideal of `D` with base `I₀`. -/
def ofSupIdeal (I₀ : Order.Ideal (SupSubalgebra D)) : Ideal D where
  carrier := { y : D | ∃ x ∈ I₀, y ⊑ x.val }
  nonempty' := ⟨⊥, ⊥, I₀.bot_mem, bot_dbaLE _⟩
  sup_mem' {y₁ y₂} := by
    rintro ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
    exact ⟨x₁ ⊔ x₂, I₀.sup_mem hx₁ hx₂, sup_dbaLE_sup h₁ h₂⟩
  mem_of_dbaLE' {y₁ y₂} hxy := by
    rintro ⟨x, hx, h₂x⟩
    exact ⟨x, hx, dbaLE_trans hxy h₂x⟩

@[simp, grind =] theorem mem_ofSupIdeal {I₀ : Order.Ideal (SupSubalgebra D)} {y : D} :
    y ∈ ofSupIdeal I₀ ↔ ∃ x ∈ I₀, y ⊑ x.val := Iff.rfl

/-- Recovering `I₀` from `ofSupIdeal I₀` by restriction to $D_\sqcup$. -/
@[simp, grind =] theorem toSupIdeal_ofSupIdeal (I₀ : Order.Ideal (SupSubalgebra D)) :
    (ofSupIdeal I₀).toSupIdeal = I₀ := by
  ext a
  refine ⟨?_, fun ha ↦ ⟨a, ha, dbaLE_refl _⟩⟩
  rintro ⟨x, hx, hax⟩
  exact I₀.lower ((SupSubalgebra.le_iff_dbaLE _ _).mpr hax) hx

/-- Reconstructing a dBa ideal `I` from `I.toSupIdeal`. -/
@[simp, grind =] theorem ofSupIdeal_toSupIdeal (I : Ideal D) :
    ofSupIdeal I.toSupIdeal = I := by
  ext y
  refine ⟨fun ⟨x, hx, hyx⟩ ↦ I.mem_of_dbaLE hyx hx,
    fun hy ↦ ⟨toSupSubalgebra y, supPart_mem_iff.mpr hy, dbaLE_sup_left y y⟩⟩

/-- Every order ideal `I₀` of $D_\sqcup$ is a base for `ofSupIdeal I₀`. -/
theorem isBase_ofSupIdeal (I₀ : Order.Ideal (SupSubalgebra D)) :
    (ofSupIdeal I₀).IsBase (Subtype.val '' (I₀ : Set (SupSubalgebra D))) := by
  ext y
  simp only [SetLike.mem_coe, mem_ofSupIdeal, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hyx⟩ ↦ ⟨x.val, ⟨x, hx, rfl⟩, hyx⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hyx⟩ ↦ ⟨x, hx, hyx⟩⟩

variable (D) in
/-- Order isomorphism between dBa ideals of `D` and Boolean order ideals of `SupSubalgebra D`. -/
def orderIsoIdealSup : Ideal D ≃o Order.Ideal (SupSubalgebra D) where
  toFun := toSupIdeal
  invFun := ofSupIdeal
  left_inv := ofSupIdeal_toSupIdeal
  right_inv := toSupIdeal_ofSupIdeal
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun h y hy ↦ ?_, fun h a ha ↦ h ha⟩
    have hy' : toSupSubalgebra y ∈ I₂.toSupIdeal := h (supPart_mem_iff.mpr hy)
    exact I₂.mem_of_dbaLE (dbaLE_sup_left y y) hy'

@[simp, grind =] theorem orderIsoIdealSup_apply (I : Ideal D) :
    orderIsoIdealSup D I = I.toSupIdeal := rfl

@[simp, grind =] theorem orderIsoIdealSup_symm_apply (I₀ : Order.Ideal (SupSubalgebra D)) :
    (orderIsoIdealSup D).symm I₀ = ofSupIdeal I₀ := rfl

end Ideal

end BooleanCorrespondence

/-! ### Primary filters, primary ideals, and Kwuida's Prime Ideal Theorem -/

section Primary

/-- A bundled **primary filter** of a double Boolean algebra `D`. -/
@[ext]
structure PrimaryFilter (D : Type*) [DoubleBooleanAlgebra D] where
  /-- The underlying filter of `D`. -/
  toFilter : Filter D
  /-- Primariness of `toFilter`. -/
  isPrimary : toFilter.IsPrimary

/-- A bundled **primary ideal** of a double Boolean algebra `D`. -/
@[ext]
structure PrimaryIdeal (D : Type*) [DoubleBooleanAlgebra D] where
  /-- The underlying ideal of `D`. -/
  toIdeal : Ideal D
  /-- Primariness of `toIdeal`. -/
  isPrimary : toIdeal.IsPrimary

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Characterization $\mathcal{F}_{\mathrm{pr}}(\mathbf{D}) = \mathcal{F}_{\mathrm{p}}(\mathbf{D})$:
a dBa filter `F` is primary iff `F.toInfPFilter` is a prime order filter of `InfSubalgebra D`. -/
theorem Filter.isPrimary_iff_isPrime_toInfPFilter {F : Filter D} :
    F.IsPrimary ↔ F.toInfPFilter.IsPrime := by
  rw [Filter.isPrimary_iff, orderPFilter_isPrime_iff, Filter.isProper_toInfPFilter_iff]
  refine ⟨fun ⟨hprop, hmem⟩ ↦ ⟨hprop, fun a ↦ hmem a.val⟩, fun ⟨hprop, hmem⟩ ↦ ⟨hprop, fun x ↦ ?_⟩⟩
  rcases hmem (toInfSubalgebra x) with hx | hnx
  · exact Or.inl (Filter.infPart_mem_iff.mp hx)
  · exact Or.inr (by simpa [InfSubalgebra.coe_compl, neg_inf_self] using hnx)

/-- Characterization $\mathcal{I}_{\mathrm{pr}}(\mathbf{D}) = \mathcal{I}_{\mathrm{p}}(\mathbf{D})$:
a dBa ideal `I` is primary iff `I.toSupIdeal` is a prime order ideal of `SupSubalgebra D`. -/
theorem Ideal.isPrimary_iff_isPrime_toSupIdeal {I : Ideal D} :
    I.IsPrimary ↔ I.toSupIdeal.IsPrime := by
  rw [Ideal.isPrimary_iff]
  refine ⟨fun ⟨hprop, hmem⟩ ↦ ?_, fun hprime ↦ ?_⟩
  · have hprop₀ : I.toSupIdeal.IsProper := Ideal.isProper_toSupIdeal_iff.mpr hprop
    exact @Order.Ideal.isPrime_of_mem_or_compl_mem _ _ I.toSupIdeal hprop₀ fun {a} ↦ hmem a.val
  · refine ⟨Ideal.isProper_toSupIdeal_iff.mp hprime.toIsProper, fun x ↦ ?_⟩
    rcases hprime.mem_or_compl_mem (x := toSupSubalgebra x) with hx | hox
    · exact Or.inl (Ideal.supPart_mem_iff.mp hx)
    · exact Or.inr (by simpa [SupSubalgebra.coe_compl, opp_sup_self] using hox)

namespace PrimaryFilter

instance instSetLike : SetLike (PrimaryFilter D) D where
  coe F := F.toFilter
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

instance instIsPrimary (F : PrimaryFilter D) : F.toFilter.IsPrimary := F.isPrimary

@[simp, grind =] theorem mem_mk {F : Filter D} {hF : F.IsPrimary} {x : D} :
    x ∈ (⟨F, hF⟩ : PrimaryFilter D) ↔ x ∈ F := Iff.rfl

@[simp, grind =] theorem mem_toFilter {F : PrimaryFilter D} {x : D} :
    x ∈ F.toFilter ↔ x ∈ F := Iff.rfl

@[simp] theorem bot_notMem (F : PrimaryFilter D) : (⊥ : D) ∉ F :=
  F.isPrimary.toIsProper.bot_notMem

@[simp] theorem top_mem (F : PrimaryFilter D) : (⊤ : D) ∈ F := F.toFilter.top_mem

theorem neg_bot_mem (F : PrimaryFilter D) : neg (⊥ : D) ∈ F := F.toFilter.neg_bot_mem

@[simp, grind =] theorem inf_mem_iff {F : PrimaryFilter D} {x y : D} :
    x ⊓ y ∈ F ↔ x ∈ F ∧ y ∈ F := F.toFilter.inf_mem_iff

@[grind =] theorem infPart_mem_iff {F : PrimaryFilter D} {x : D} : x ⊓ x ∈ F ↔ x ∈ F :=
  F.toFilter.infPart_mem_iff

theorem mem_of_dbaLE {F : PrimaryFilter D} {x y : D} (hxy : x ⊑ y) (hx : x ∈ F) : y ∈ F :=
  F.toFilter.mem_of_dbaLE hxy hx

theorem mem_or_neg_mem (F : PrimaryFilter D) (x : D) : x ∈ F ∨ neg x ∈ F :=
  F.isPrimary.mem_or_neg_mem x

@[simp, grind =] theorem neg_mem_iff {F : PrimaryFilter D} {x : D} : neg x ∈ F ↔ x ∉ F :=
  F.isPrimary.neg_mem_iff

variable (D) in
/-- Bijective correspondence between primary filters of `D` and prime filters of
`InfSubalgebra D`. -/
def equivPrimePFilterInf :
    PrimaryFilter D ≃ { F₀ : Order.PFilter (InfSubalgebra D) // F₀.IsPrime } where
  toFun F := ⟨F.toFilter.toInfPFilter, Filter.isPrimary_iff_isPrime_toInfPFilter.mp F.isPrimary⟩
  invFun F₀ :=
    ⟨Filter.ofInfPFilter F₀.val, Filter.isPrimary_iff_isPrime_toInfPFilter.mpr <| by
      simpa only [Filter.toInfPFilter_ofInfPFilter] using F₀.property⟩
  left_inv F := PrimaryFilter.ext (Filter.ofInfPFilter_toInfPFilter F.toFilter)
  right_inv F₀ := Subtype.ext (Filter.toInfPFilter_ofInfPFilter F₀.val)

@[simp, grind =] theorem coe_equivPrimePFilterInf_apply (F : PrimaryFilter D) :
    (equivPrimePFilterInf D F).val = F.toFilter.toInfPFilter := rfl

@[simp, grind =] theorem toFilter_equivPrimePFilterInf_symm
    (F₀ : { F₀ : Order.PFilter (InfSubalgebra D) // F₀.IsPrime }) :
    ((equivPrimePFilterInf D).symm F₀).toFilter = Filter.ofInfPFilter F₀.val := rfl

end PrimaryFilter

namespace PrimaryIdeal

instance instSetLike : SetLike (PrimaryIdeal D) D where
  coe I := I.toIdeal
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

instance instIsPrimary (I : PrimaryIdeal D) : I.toIdeal.IsPrimary := I.isPrimary

@[simp, grind =] theorem mem_mk {I : Ideal D} {hI : I.IsPrimary} {x : D} :
    x ∈ (⟨I, hI⟩ : PrimaryIdeal D) ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toIdeal {I : PrimaryIdeal D} {x : D} :
    x ∈ I.toIdeal ↔ x ∈ I := Iff.rfl

@[simp] theorem top_notMem (I : PrimaryIdeal D) : (⊤ : D) ∉ I :=
  I.isPrimary.toIsProper.top_notMem

@[simp] theorem bot_mem (I : PrimaryIdeal D) : (⊥ : D) ∈ I := I.toIdeal.bot_mem

theorem opp_top_mem (I : PrimaryIdeal D) : opp (⊤ : D) ∈ I := I.toIdeal.opp_top_mem

@[simp, grind =] theorem sup_mem_iff {I : PrimaryIdeal D} {x y : D} :
    x ⊔ y ∈ I ↔ x ∈ I ∧ y ∈ I := I.toIdeal.sup_mem_iff

@[grind =] theorem supPart_mem_iff {I : PrimaryIdeal D} {x : D} : x ⊔ x ∈ I ↔ x ∈ I :=
  I.toIdeal.supPart_mem_iff

theorem mem_of_dbaLE {I : PrimaryIdeal D} {x y : D} (hxy : x ⊑ y) (hy : y ∈ I) : x ∈ I :=
  I.toIdeal.mem_of_dbaLE hxy hy

theorem mem_or_opp_mem (I : PrimaryIdeal D) (x : D) : x ∈ I ∨ opp x ∈ I :=
  I.isPrimary.mem_or_opp_mem x

@[simp, grind =] theorem opp_mem_iff {I : PrimaryIdeal D} {x : D} : opp x ∈ I ↔ x ∉ I :=
  I.isPrimary.opp_mem_iff

variable (D) in
/-- Bijective correspondence between primary ideals of `D` and prime ideals of
`SupSubalgebra D`. -/
def equivPrimeIdealSup :
    PrimaryIdeal D ≃ { I₀ : Order.Ideal (SupSubalgebra D) // I₀.IsPrime } where
  toFun I := ⟨I.toIdeal.toSupIdeal, Ideal.isPrimary_iff_isPrime_toSupIdeal.mp I.isPrimary⟩
  invFun I₀ :=
    ⟨Ideal.ofSupIdeal I₀.val, Ideal.isPrimary_iff_isPrime_toSupIdeal.mpr <| by
      simpa only [Ideal.toSupIdeal_ofSupIdeal] using I₀.property⟩
  left_inv I := PrimaryIdeal.ext (Ideal.ofSupIdeal_toSupIdeal I.toIdeal)
  right_inv I₀ := Subtype.ext (Ideal.toSupIdeal_ofSupIdeal I₀.val)

@[simp, grind =] theorem coe_equivPrimeIdealSup_apply (I : PrimaryIdeal D) :
    (equivPrimeIdealSup D I).val = I.toIdeal.toSupIdeal := rfl

@[simp, grind =] theorem toIdeal_equivPrimeIdealSup_symm
    (I₀ : { I₀ : Order.Ideal (SupSubalgebra D) // I₀.IsPrime }) :
    ((equivPrimeIdealSup D).symm I₀).toIdeal = Ideal.ofSupIdeal I₀.val := rfl

end PrimaryIdeal

end Primary

/-! ### Kwuida's Prime Ideal Theorem and extension of proper filters/ideals -/

section PrimeIdealTheorem

private lemma exists_primaryFilter_disjoint {D : Type*} [DoubleBooleanAlgebra D]
    {F : Filter D} {I : Ideal D} (hFI : Disjoint (F : Set D) I) :
    ∃ G : PrimaryFilter D, F ≤ G.toFilter ∧ Disjoint (G : Set D) I := by
  let S : Set (Filter D) := { F' : Filter D | F ≤ F' ∧ Disjoint (F' : Set D) I }
  have hzorn : ∃ G, F ≤ G ∧ Maximal (· ∈ S) G := by
    refine zorn_le_nonempty₀ S ?_ F ⟨le_rfl, hFI⟩
    intro c hcS hc F₀ hF₀
    let U : Filter D :=
      { carrier := ⋃ F' ∈ c, (F' : Set D)
        nonempty' :=
          let ⟨x, hx⟩ := F₀.nonempty
          ⟨x, Set.mem_biUnion hF₀ hx⟩
        inf_mem' {x y} := by
          simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
          rintro ⟨F₁, hF₁, hx⟩ ⟨F₂, hF₂, hy⟩
          rcases hc.total hF₁ hF₂ with h12 | h21
          · exact ⟨F₂, hF₂, F₂.inf_mem (h12 hx) hy⟩
          · exact ⟨F₁, hF₁, F₁.inf_mem hx (h21 hy)⟩
        mem_of_dbaLE' {x y} hxy := by
          simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
          rintro ⟨F₁, hF₁, hx⟩
          exact ⟨F₁, hF₁, F₁.mem_of_dbaLE hxy hx⟩ }
    refine ⟨U, ⟨fun x hx ↦ Set.mem_biUnion hF₀ ((hcS hF₀).1 hx), ?_⟩,
      fun F₁ hF₁ x hx ↦ Set.mem_biUnion hF₁ hx⟩
    rw [Set.disjoint_left]
    intro x hxU hxI
    rcases Set.mem_iUnion₂.mp hxU with ⟨F₁, hF₁, hxF₁⟩
    exact Set.disjoint_left.mp (hcS hF₁).2 hxF₁ hxI
  rcases hzorn with ⟨G, hFG, ⟨_, hGI⟩, hmax⟩
  have hGprop : G.IsProper :=
    Filter.isProper_of_notMem (Set.disjoint_right.mp hGI I.bot_mem)
  have hGprim : G.IsPrimary := by
    refine ⟨fun x ↦ ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    rcases hcon with ⟨hxG, hnxG⟩
    have hdisj_bad :
        ∀ a : D, a ∉ G → ¬ Disjoint (Filter.generate (insert a (G : Set D)) : Set D) I :=
      fun a ha hdisj ↦ by
        have hle : G ≤ Filter.generate (insert a (G : Set D)) :=
          fun z hz ↦ Filter.subset_generate _ (Set.mem_insert_of_mem a hz)
        have hmemS : Filter.generate (insert a (G : Set D)) ∈ S :=
          ⟨hFG.trans hle, hdisj⟩
        have hle' := hmax hmemS hle
        exact ha (hle' (Filter.subset_generate _ (Set.mem_insert a _)))
    obtain ⟨i₁, hi₁G, hi₁I⟩ := Set.not_disjoint_iff.mp (hdisj_bad x hxG)
    obtain ⟨i₂, hi₂G, hi₂I⟩ := Set.not_disjoint_iff.mp (hdisj_bad (neg x) hnxG)
    obtain ⟨g₁, hg₁, hgx₁⟩ := Filter.mem_generate_insert_iff.mp hi₁G
    obtain ⟨g₂, hg₂, hgx₂⟩ := Filter.mem_generate_insert_iff.mp hi₂G
    let g := g₁ ⊓ g₂
    have hgG : g ∈ G := G.inf_mem hg₁ hg₂
    have hle₁ : g ⊓ x ⊑ i₁ :=
      dbaLE_trans (inf_dbaLE_inf_right (inf_dbaLE_left g₁ g₂) x) hgx₁
    have hle₂ : g ⊓ neg x ⊑ i₂ :=
      dbaLE_trans (inf_dbaLE_inf_right (inf_dbaLE_right g₁ g₂) (neg x)) hgx₂
    have hkwuida : g ⊓ g ⊑ i₁ ⊔ i₂ :=
      dbaLE_trans (inf_self_dbaLE_inf_sup_inf_neg g x) (sup_dbaLE_sup hle₁ hle₂)
    have hmemG : i₁ ⊔ i₂ ∈ G := G.mem_of_dbaLE hkwuida (G.inf_mem hgG hgG)
    have hmemI : i₁ ⊔ i₂ ∈ I := I.sup_mem hi₁I hi₂I
    exact Set.disjoint_left.mp hGI hmemG hmemI
  exact ⟨⟨G, hGprim⟩, hFG, hGI⟩

/-- **Kwuida's Prime Ideal Theorem for Double Boolean Algebras**:
any disjoint pair of a filter `F` and an ideal `I` extends to a disjoint pair consisting of a
primary filter `G` and a primary ideal `J`. -/
theorem exists_primaryFilter_primaryIdeal_disjoint {D : Type*} [DoubleBooleanAlgebra D]
    {F : Filter D} {I : Ideal D} (hFI : Disjoint (F : Set D) I) :
    ∃ G : PrimaryFilter D, ∃ J : PrimaryIdeal D,
      F ≤ G.toFilter ∧ I ≤ J.toIdeal ∧ Disjoint (G : Set D) J := by
  obtain ⟨G, hFG, hGI⟩ := exists_primaryFilter_disjoint hFI
  let _ : DoubleBooleanAlgebra (Dual D) := dualDBA
  let Fdual : Filter (Dual D) := Ideal.toDualFilter I
  let Idual : Ideal (Dual D) :=
    { carrier := Dual.val ⁻¹' (G : Set D)
      nonempty' := let ⟨x, hx⟩ := G.toFilter.nonempty; ⟨⟨x⟩, hx⟩
      sup_mem' {x y} hx hy := G.toFilter.inf_mem hx hy
      mem_of_dbaLE' {x y} hxy hy :=
        G.toFilter.mem_of_dbaLE ((dualDBA_le_iff x.val y.val).mp hxy) hy }
  have hdisjDual : Disjoint (Fdual : Set (Dual D)) Idual := by
    rw [Set.disjoint_left]
    intro x hxF hxI
    exact Set.disjoint_right.mp hGI hxF hxI
  obtain ⟨Jdual, hIJdual, hGdual⟩ := exists_primaryFilter_disjoint hdisjDual
  let J0 : Ideal D :=
    { carrier := Dual.mk ⁻¹' Jdual.toFilter.carrier
      nonempty' := let ⟨x, hx⟩ := Jdual.toFilter.nonempty; ⟨x.val, hx⟩
      sup_mem' {x y} hx hy := Jdual.toFilter.inf_mem hx hy
      mem_of_dbaLE' {x y} hxy hy :=
        Jdual.toFilter.mem_of_dbaLE ((dualDBA_le_iff y x).mpr hxy) hy }
  have hJprim : J0.IsPrimary := by
    refine @Ideal.IsPrimary.mk D _ J0 ?_ (fun x ↦ ?_)
    · refine ⟨fun huniv ↦ Jdual.isPrimary.toIsProper.ne_univ ?_⟩
      ext ⟨a⟩
      have ha : a ∈ J0 := by rw [← SetLike.mem_coe, huniv]; trivial
      exact ⟨fun _ ↦ trivial, fun _ ↦ ha⟩
    · exact Jdual.isPrimary.mem_or_neg_mem ⟨x⟩
  let J : PrimaryIdeal D := ⟨J0, hJprim⟩
  refine ⟨G, J, hFG, fun x hx ↦ hIJdual hx, ?_⟩
  rw [Set.disjoint_left]
  intro x hxG hxJ
  exact Set.disjoint_left.mp hGdual (show (⟨x⟩ : Dual D) ∈ Jdual from hxJ)
    (show (⟨x⟩ : Dual D) ∈ Idual from hxG)

/-- Every proper filter of a double Boolean algebra extends to a primary filter. -/
theorem Filter.IsProper.exists_le_primaryFilter {D : Type*} [DoubleBooleanAlgebra D]
    {F : Filter D} (hF : F.IsProper) :
    ∃ G : PrimaryFilter D, F ≤ G.toFilter := by
  have hprop : F.toInfPFilter.dual.IsProper := by
    rw [Order.Ideal.isProper_iff]
    intro h
    apply hF.ne_univ
    ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    have hbotDual : OrderDual.toDual (⊥ : InfSubalgebra D) ∈ F.toInfPFilter.dual := by
      rw [← SetLike.mem_coe, h]; trivial
    have hbot : (⊥ : D) ∈ F := hbotDual
    exact F.mem_of_dbaLE (bot_dbaLE x) hbot
  obtain ⟨M, hFM, hmax⟩ := hprop.exists_le_maximal
  have hMprime : M.IsPrime := @Order.Ideal.IsMaximal.isPrime _ _ M hmax
  let P₀ : Order.PFilter (InfSubalgebra D) := ⟨M⟩
  have hP₀ : P₀.IsPrime := by
    rw [orderPFilter_isPrime_iff]
    refine ⟨fun h ↦ hmax.toIsProper.ne_univ ?_, fun a ↦ ?_⟩
    · ext x
      exact Set.ext_iff.mp h (OrderDual.ofDual x)
    · have hm := @Order.Ideal.IsPrime.mem_or_compl_mem _ _ (OrderDual.toDual a) M hMprime
      simpa [P₀] using hm
  refine ⟨(PrimaryFilter.equivPrimePFilterInf D).symm ⟨P₀, hP₀⟩, fun x hx ↦ ?_⟩
  exact ⟨toInfSubalgebra x, hFM (Filter.infPart_mem_iff.mpr hx), inf_dbaLE_left x x⟩

/-- Every proper ideal of a double Boolean algebra extends to a primary ideal. -/
theorem Ideal.IsProper.exists_le_primaryIdeal {D : Type*} [DoubleBooleanAlgebra D]
    {I : Ideal D} (hI : I.IsProper) :
    ∃ J : PrimaryIdeal D, I ≤ J.toIdeal := by
  obtain ⟨M, hIM, hmax⟩ := (Ideal.isProper_toSupIdeal_iff.mpr hI).exists_le_maximal
  have hMprime : M.IsPrime := @Order.Ideal.IsMaximal.isPrime _ _ M hmax
  refine ⟨(PrimaryIdeal.equivPrimeIdealSup D).symm ⟨M, hMprime⟩, fun x hx ↦ ?_⟩
  exact ⟨toSupSubalgebra x, hIM (Ideal.supPart_mem_iff.mpr hx), dbaLE_sup_left x x⟩

end PrimeIdealTheorem

/-! ### Wille's standard context $\mathbb{K}(\mathbf{D})$ and derivation identities -/

section StandardContext

variable {D : Type*} [DoubleBooleanAlgebra D]

namespace PrimaryFilter

/-- Basic set $F_x := \{F \in \mathcal{F}_{\mathrm{pr}}(\mathbf{D}) \mid x \in F\}$. -/
def basicSet (x : D) : Set (PrimaryFilter D) := { F | x ∈ F }

theorem basicSet_def (x : D) : basicSet x = { F : PrimaryFilter D | x ∈ F } := rfl

@[simp, grind =] theorem mem_basicSet {x : D} {F : PrimaryFilter D} :
    F ∈ basicSet x ↔ x ∈ F := Iff.rfl

@[simp, grind =] theorem basicSet_bot : basicSet (⊥ : D) = ∅ := by
  ext F; simp

@[simp, grind =] theorem basicSet_top : basicSet (⊤ : D) = Set.univ := by
  ext F; simp

@[grind =] theorem basicSet_neg_bot : basicSet (neg (⊥ : D)) = Set.univ := by
  ext F; simp

/-- Complement identity $(F_x)^c = F_{\neg x}$. -/
@[simp, grind =] theorem basicSet_compl (x : D) : (basicSet x)ᶜ = basicSet (neg x) := by
  ext F; simp

/-- Intersection identity $F_x \cap F_y = F_{x \sqcap y}$. -/
@[simp, grind =] theorem basicSet_inter_inf (x y : D) :
    basicSet x ∩ basicSet y = basicSet (x ⊓ y) := by
  ext F; simp

/-- Idempotence-projection identity $F_{x \sqcap x} = F_x$. -/
@[simp, grind =] theorem basicSet_infPart (x : D) : basicSet (x ⊓ x) = basicSet x := by
  ext F; simp

end PrimaryFilter

namespace PrimaryIdeal

/-- Basic set $I_x := \{I \in \mathcal{I}_{\mathrm{pr}}(\mathbf{D}) \mid x \in I\}$. -/
def basicSet (x : D) : Set (PrimaryIdeal D) := { I | x ∈ I }

theorem basicSet_def (x : D) : basicSet x = { I : PrimaryIdeal D | x ∈ I } := rfl

@[simp, grind =] theorem mem_basicSet {x : D} {I : PrimaryIdeal D} :
    I ∈ basicSet x ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem basicSet_top : basicSet (⊤ : D) = ∅ := by
  ext I; simp

@[simp, grind =] theorem basicSet_bot : basicSet (⊥ : D) = Set.univ := by
  ext I; simp

@[grind =] theorem basicSet_opp_top : basicSet (opp (⊤ : D)) = Set.univ := by
  ext I; simp

/-- Complement identity $(I_x)^c = I_{\lrcorner x}$. -/
@[simp, grind =] theorem basicSet_compl (x : D) : (basicSet x)ᶜ = basicSet (opp x) := by
  ext I; simp

/-- Intersection identity $I_x \cap I_y = I_{x \sqcup y}$. -/
@[simp, grind =] theorem basicSet_inter_sup (x y : D) :
    basicSet x ∩ basicSet y = basicSet (x ⊔ y) := by
  ext I; simp

/-- Idempotence-projection identity $I_{x \sqcup x} = I_x$. -/
@[simp, grind =] theorem basicSet_supPart (x : D) : basicSet (x ⊔ x) = basicSet x := by
  ext I; simp

end PrimaryIdeal

/-- Wille's standard context incidence relation $\Delta$ on
$\mathcal{F}_{\mathrm{pr}}(\mathbf{D}) \times \mathcal{I}_{\mathrm{pr}}(\mathbf{D})$:
$F \mathrel{\Delta} I \iff F \cap I \ne \emptyset$. -/
def standardRel (F : PrimaryFilter D) (I : PrimaryIdeal D) : Prop :=
  ((F : Set D) ∩ (I : Set D)).Nonempty

theorem standardRel_def (F : PrimaryFilter D) (I : PrimaryIdeal D) :
    standardRel F I ↔ ((F : Set D) ∩ (I : Set D)).Nonempty := Iff.rfl

/-- Complementary standard context incidence relation $\nabla$ on
$\mathcal{F}_{\mathrm{pr}}(\mathbf{D}) \times \mathcal{I}_{\mathrm{pr}}(\mathbf{D})$:
$F \mathrel{\nabla} I \iff F \cap I = \emptyset$. -/
def complStandardRel (F : PrimaryFilter D) (I : PrimaryIdeal D) : Prop :=
  Disjoint (F : Set D) (I : Set D)

theorem complStandardRel_def (F : PrimaryFilter D) (I : PrimaryIdeal D) :
    complStandardRel F I ↔ Disjoint (F : Set D) (I : Set D) := Iff.rfl

@[simp, grind =] theorem complStandardRel_iff_not_standardRel
    (F : PrimaryFilter D) (I : PrimaryIdeal D) :
    complStandardRel F I ↔ ¬ standardRel F I :=
  Set.disjoint_iff_inter_eq_empty.trans Set.not_nonempty_iff_eq_empty.symm

/-- Derivation of $F_x$ in Wille's standard context $\mathbb{K}(\mathbf{D})$:
$F_x' = I_{x_{\sqcap\sqcup}}$. -/
theorem PrimaryFilter.upperPolar_basicSet (x : D) :
    upperPolar (standardRel (D := D)) (PrimaryFilter.basicSet x) =
      PrimaryIdeal.basicSet ((x ⊓ x) ⊔ (x ⊓ x)) := by
  ext I
  simp only [mem_upperPolar_iff, PrimaryFilter.mem_basicSet, PrimaryIdeal.mem_basicSet,
    standardRel_def]
  refine ⟨fun h ↦ ?_, fun hx F hFx ↦
    ⟨x ⊓ x, F.infPart_mem_iff.mpr hFx, I.supPart_mem_iff.mp hx⟩⟩
  by_contra hnx
  have hdisj : Disjoint (Filter.generate ({x} : Set D) : Set D) I.toIdeal := by
    rw [Set.disjoint_left]
    intro y hyF hyI
    have hyF' : x ⊓ x ⊑ y := by
      have hs := Set.ext_iff.mp (Filter.generate_singleton x) y
      exact hs.mp hyF
    exact hnx (I.supPart_mem_iff.mpr (I.mem_of_dbaLE hyF' hyI))
  obtain ⟨G, J, hFG, hIJ, hGJ⟩ := exists_primaryFilter_primaryIdeal_disjoint hdisj
  have hxG : x ∈ G := hFG (Filter.subset_generate ({x} : Set D) (Set.mem_singleton x))
  rcases h hxG with ⟨y, hyG, hyI⟩
  exact Set.disjoint_left.mp hGJ hyG (hIJ hyI)

/-- Derivation of $I_x$ in Wille's standard context $\mathbb{K}(\mathbf{D})$:
$I_x' = F_{x_{\sqcup\sqcap}}$. -/
theorem PrimaryIdeal.lowerPolar_basicSet (x : D) :
    lowerPolar (standardRel (D := D)) (PrimaryIdeal.basicSet x) =
      PrimaryFilter.basicSet ((x ⊔ x) ⊓ (x ⊔ x)) := by
  ext F
  simp only [mem_lowerPolar_iff, PrimaryIdeal.mem_basicSet, PrimaryFilter.mem_basicSet,
    standardRel_def]
  refine ⟨fun h ↦ ?_, fun hx I hIx ↦
    ⟨x ⊔ x, F.infPart_mem_iff.mp hx, I.supPart_mem_iff.mpr hIx⟩⟩
  by_contra hnx
  have hdisj : Disjoint (F.toFilter : Set D) (Ideal.generate ({x} : Set D) : Set D) := by
    rw [Set.disjoint_right]
    intro y hyI hyF
    have hyI' : y ⊑ x ⊔ x := by
      have hs := Set.ext_iff.mp (Ideal.generate_singleton x) y
      exact hs.mp hyI
    exact hnx (F.infPart_mem_iff.mpr (F.mem_of_dbaLE hyI' hyF))
  obtain ⟨G, J, hFG, hIJ, hGJ⟩ := exists_primaryFilter_primaryIdeal_disjoint hdisj
  have hxJ : x ∈ J := hIJ (Ideal.subset_generate ({x} : Set D) (Set.mem_singleton x))
  rcases h hxJ with ⟨y, hyF, hyJ⟩
  exact Set.disjoint_left.mp hGJ (hFG hyF) hyJ

end StandardContext

end Order.DoubleBooleanAlgebra

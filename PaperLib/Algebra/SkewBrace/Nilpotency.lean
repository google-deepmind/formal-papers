module

public import PaperLib.Algebra.SkewBrace.Series
public import PaperLib.Algebra.SkewBrace.Trifactorized
public import PaperLib.GroupTheory.Finite.PiNilpotent

import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Ideal Commutators, Centralizers, Global Nilpotency Equivalences, and Sylow Decompositions

This module develops:

1. **Ideal commutators and the descending central series**: the ideal commutator $[I, J]^A$
   (`SkewLeftBrace.idealCommutator` / `SkewLeftBrace.Ideal.commutator`), symmetry, monotonicity,
   surjective functoriality, finite and arbitrary join distributivity, central factor duality, and
   the $0$-indexed descending central series $\Gamma_{n+1}(A)$ (`SkewLeftBrace.lowerCentralSeries`),
   culminating in $\zeta_n(A) = \top \iff \Gamma_{n+1}(A) = \bot$.
2. **Ideal and factor centralizers**: the ideal centralizer $C_A(I)$
   (`SkewLeftBrace.Ideal.centralizer`) and factor centralizer $C_A(I / J)$
   (`SkewLeftBrace.Ideal.factorCentralizer`), proved unconditionally without finiteness hypotheses.
3. **Global nilpotency equivalences and closure properties**: without finiteness assumptions,
   `IsSocleNilpotent A ↔ IsRightNilpotent A ∧ Group.IsNilpotent (Multiplicative A)` and
   `IsCentrallyNilpotent A ↔ IsSocleNilpotent A ∧ IsLeftNilpotent A`, nilpotency of both $(A, +)$
   and $(A, \cdot)$ for centrally nilpotent skew left braces, and closure of central nilpotency
   under subbraces, binary products, and finite indexed products.
4. **Hall and Sylow decompositions of finite skew left braces**: the canonical strong-left-ideal
   Hall $\pi$-subbrace (`SkewLeftBrace.nilpotentHallSubbrace`) when $(A, +)$ is nilpotent, and the
   canonical Hall $\pi$-ideal (`SkewLeftBrace.centrallyNilpotentHallIdeal`), binary Hall direct
   product (`SkewLeftBrace.hallProdEquiv`), and Sylow direct product (`SkewLeftBrace.sylowPiEquiv`,
   `SkewLeftBrace.eq_iSup_sylowIdeal`) for finite centrally nilpotent skew left braces.
5. **Domain-authentic `[Nontrivial]` separation witnesses**: separating lateral nilpotency from
   socle nilpotency on $S_3$, and right + socle nilpotency from left + central nilpotency on the
   semidirect brace $\mathbb{Z}/3\mathbb{Z} \rtimes \mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `SkewLeftBrace.idealCommutator`, `SkewLeftBrace.Ideal.commutator`,
  `SkewLeftBrace.idealCommutator_le_iff`, `SkewLeftBrace.idealCommutator_symm`,
  `SkewLeftBrace.idealCommutator_sup_right`, `SkewLeftBrace.idealCommutator_sup_left`,
  `SkewLeftBrace.idealCommutator_sSup_left`, `SkewLeftBrace.idealCommutator_sSup_right`,
  `SkewLeftBrace.map_idealCommutator`, `SkewLeftBrace.map_quotient_le_socle_iff`,
  `SkewLeftBrace.map_quotient_le_center_iff`.
- `SkewLeftBrace.lowerCentralSeries`, `SkewLeftBrace.lowerCentralSeries_le_upperCentralSeries_iff`,
  `SkewLeftBrace.upperCentralSeries_eq_top_iff_lowerCentralSeries_eq_bot`,
  `SkewLeftBrace.isCentrallyNilpotent_iff_lowerCentralSeries`.
- `SkewLeftBrace.Ideal.centralizer`, `SkewLeftBrace.Ideal.idealCommutator_centralizer_eq_bot`,
  `SkewLeftBrace.Ideal.le_centralizer_iff`, `SkewLeftBrace.Ideal.factorCentralizer`,
  `SkewLeftBrace.Ideal.le_factorCentralizer_iff`, `SkewLeftBrace.Ideal.factorCentralizer_quotient`.
- `SkewLeftBrace.isSocleNilpotent_iff_isRightNilpotent_and_isNilpotent`,
  `SkewLeftBrace.isCentrallyNilpotent_iff_isSocleNilpotent_and_isLeftNilpotent`,
  `SkewLeftBrace.isCentrallyNilpotent_iff_isLeftNilpotent_and_isRightNilpotent_and_isNilpotent`,
  `SkewLeftBrace.IsCentrallyNilpotent.toIsLeftNilpotent`,
  `SkewLeftBrace.IsCentrallyNilpotent.toIsRightNilpotent`,
  `SkewLeftBrace.IsCentrallyNilpotent.isNilpotent_addGroup`,
  `SkewLeftBrace.IsCentrallyNilpotent.isNilpotent_mulGroup`,
  `SkewLeftBrace.instIsCentrallyNilpotentSubtype`, `SkewLeftBrace.instIsCentrallyNilpotentProd`,
  `SkewLeftBrace.instIsCentrallyNilpotentPi`.
- `SkewLeftBrace.nilpotentHallSubbrace`, `SkewLeftBrace.centrallyNilpotentHallIdeal`,
  `SkewLeftBrace.sylowIdeal`, `SkewLeftBrace.isSylowSubbrace_iff_eq_sylowIdeal`,
  `SkewLeftBrace.hallProdEquiv`, `SkewLeftBrace.sylowPiEquiv`,
  `SkewLeftBrace.sylowPiEquiv_apply_single`, `SkewLeftBrace.eq_iSup_sylowIdeal`.
- `SkewLeftBrace.exists_nontrivial_leftRightNilpotent_not_socleNilpotent`,
  `SkewLeftBrace.exists_nontrivial_socleNilpotent_not_leftNilpotent`.

## References

* Martyn R. Dixon, Leonid A. Kurdachenko, Igor Ya. Subbotin, *On the structure of braces whose
  subideals are ideals*, arXiv:2508.13133 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace SkewLeftBrace

open PaperLib
open PaperLib.SkewLeftBrace

/-! ### 1. Ideal Commutator and Descending Central Series -/

section IdealCommutator

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- The **ideal commutator** $[I, J]^A$ (`SkewLeftBrace.idealCommutator I J : Ideal A`) of two
ideals $I, J$ of $A$, defined as the ideal closure of
$(I \ast J) \sqcup (J \ast I) \sqcup [I, J]_+$. -/
def idealCommutator (I J : Ideal A) : Ideal A :=
  Ideal.closure
    ((starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔
      addCommSubgroup (I : Set A) J : AddSubgroup A) : Set A)

/-- Definitional expansion of `SkewLeftBrace.idealCommutator`. -/
theorem idealCommutator_def (I J : Ideal A) :
    idealCommutator I J = Ideal.closure
      ((starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔
        addCommSubgroup (I : Set A) J : AddSubgroup A) : Set A) := rfl

/-- Dot-notation alias `I.commutator J` for `SkewLeftBrace.idealCommutator I J`. -/
abbrev Ideal.commutator (I J : Ideal A) : Ideal A := idealCommutator I J

/-- Universal property of `idealCommutator`: $[I, J]^A \le K$ iff $I \ast J \le K_+$,
$J \ast I \le K_+$, and $[I, J]_+ \le K_+$. -/
@[simp, grind =]
theorem idealCommutator_le_iff {I J K : Ideal A} :
    idealCommutator I J ≤ K ↔
      starSubgroup (I : Set A) J ≤ K.toAddSubgroup ∧
        starSubgroup (J : Set A) I ≤ K.toAddSubgroup ∧
        addCommSubgroup (I : Set A) J ≤ K.toAddSubgroup := by
  rw [idealCommutator_def, Ideal.closure_le]
  change ((starSubgroup (I : Set A) J ⊔ starSubgroup (J : Set A) I ⊔
    addCommSubgroup (I : Set A) J : AddSubgroup A) ≤ K.toAddSubgroup) ↔ _
  rw [sup_le_iff, sup_le_iff, and_assoc]

/-- Elements of `I * J` lie in `idealCommutator I J`. -/
theorem star_mem_idealCommutator_left {I J : Ideal A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    star x y ∈ idealCommutator I J :=
  (idealCommutator_le_iff.mp le_rfl).1 (star_mem_starSubgroup hx hy)

/-- Elements of `J * I` lie in `idealCommutator I J`. -/
theorem star_mem_idealCommutator_right {I J : Ideal A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    star y x ∈ idealCommutator I J :=
  (idealCommutator_le_iff.mp le_rfl).2.1 (star_mem_starSubgroup hy hx)

/-- Additive commutators of elements of `I` and `J` lie in `idealCommutator I J`. -/
theorem addComm_mem_idealCommutator {I J : Ideal A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    x + y - x - y ∈ idealCommutator I J :=
  (idealCommutator_le_iff.mp le_rfl).2.2 (addComm_mem_addCommSubgroup hx hy)

/-- Symmetry of the ideal commutator: $[I, J]^A = [J, I]^A$. -/
theorem idealCommutator_symm (I J : Ideal A) : idealCommutator I J = idealCommutator J I := by
  refine le_antisymm ?_ ?_ <;> rw [idealCommutator_le_iff]
  · exact ⟨(idealCommutator_le_iff.mp le_rfl).2.1, (idealCommutator_le_iff.mp le_rfl).1,
      addCommSubgroup_symm (I : Set A) J ▸ (idealCommutator_le_iff.mp le_rfl).2.2⟩
  · exact ⟨(idealCommutator_le_iff.mp le_rfl).2.1, (idealCommutator_le_iff.mp le_rfl).1,
      addCommSubgroup_symm (J : Set A) I ▸ (idealCommutator_le_iff.mp le_rfl).2.2⟩

/-- Left containment $[I, J]^A \le I$. -/
theorem idealCommutator_le_left (I J : Ideal A) : idealCommutator I J ≤ I := by
  rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
  refine ⟨fun u hu b _ ↦ I.star_mem_right hu b, fun b _ u hu ↦ I.star_mem_left b hu,
    fun u hu b _ ↦ ?_⟩
  have hconj : b + (-u) + -b ∈ I := I.add_conj_mem (neg_mem hu) b
  have heq : u + b - u - b = u + (b + (-u) + -b) := by simp [sub_eq_add_neg, add_assoc]
  exact heq ▸ add_mem hu hconj

/-- Right containment $[I, J]^A \le J$. -/
theorem idealCommutator_le_right (I J : Ideal A) : idealCommutator I J ≤ J :=
  idealCommutator_symm I J ▸ idealCommutator_le_left J I

/-- Intersection containment $[I, J]^A \le I \sqcap J$. -/
theorem idealCommutator_le_inf (I J : Ideal A) : idealCommutator I J ≤ I ⊓ J :=
  le_inf (idealCommutator_le_left I J) (idealCommutator_le_right I J)

/-- Monotonicity of `idealCommutator` in both arguments. -/
theorem idealCommutator_mono {I₁ I₂ J₁ J₂ : Ideal A} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    idealCommutator I₁ J₁ ≤ idealCommutator I₂ J₂ :=
  idealCommutator_le_iff.mpr
    ⟨(starSubgroup_mono hI hJ).trans (idealCommutator_le_iff.mp le_rfl).1,
     (starSubgroup_mono hJ hI).trans (idealCommutator_le_iff.mp le_rfl).2.1,
     (addCommSubgroup_mono hI hJ).trans (idealCommutator_le_iff.mp le_rfl).2.2⟩

/-- The ideal commutator with `⊥` on the left is `⊥`. -/
@[simp, grind =] theorem idealCommutator_bot_left (J : Ideal A) : idealCommutator ⊥ J = ⊥ :=
  le_bot_iff.mp (idealCommutator_le_left ⊥ J)

/-- The ideal commutator with `⊥` on the right is `⊥`. -/
@[simp, grind =] theorem idealCommutator_bot_right (I : Ideal A) : idealCommutator I ⊥ = ⊥ :=
  le_bot_iff.mp (idealCommutator_le_right I ⊥)

private lemma ideal_map_le_iff_le_comap {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    {M : Ideal A} {K : Ideal B} : M.map hf ≤ K ↔ M ≤ K.comap f :=
  ⟨fun h a ha ↦ h ⟨a, ha, rfl⟩, by rintro h _ ⟨a, ha, rfl⟩; exact h ha⟩

/-- Surjective skew left brace homomorphisms preserve ideal commutators:
$f([I, J]^A) = [f(I), f(J)]^B$. -/
theorem map_idealCommutator {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (I J : Ideal A) :
    (idealCommutator I J).map hf = idealCommutator (I.map hf) (J.map hf) := by
  refine le_antisymm ?_ ?_
  · rw [ideal_map_le_iff_le_comap, idealCommutator_le_iff, starSubgroup_le_iff,
      starSubgroup_le_iff, addCommSubgroup_le_iff]
    refine ⟨fun x hx y hy ↦ ?_, fun y hy x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · change f (star x y) ∈ idealCommutator (I.map hf) (J.map hf)
      rw [f.map_star]; exact star_mem_idealCommutator_left ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    · change f (star y x) ∈ idealCommutator (I.map hf) (J.map hf)
      rw [f.map_star]; exact star_mem_idealCommutator_right ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    · change f (x + y - x - y) ∈ idealCommutator (I.map hf) (J.map hf)
      rw [f.map_sub, f.map_sub, f.map_add]
      exact addComm_mem_idealCommutator ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨star x y, star_mem_idealCommutator_left hx hy, f.map_star x y⟩
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
      exact ⟨star y x, star_mem_idealCommutator_right hx hy, f.map_star y x⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine ⟨x + y - x - y, addComm_mem_idealCommutator hx hy, ?_⟩
      rw [f.map_sub, f.map_sub, f.map_add]

/-- **Right binary join distributivity of `idealCommutator`**:
$[I, J \sqcup K]^A = [I, J]^A \sqcup [I, K]^A$. -/
theorem idealCommutator_sup_right (I J K : Ideal A) :
    idealCommutator I (J ⊔ K) = idealCommutator I J ⊔ idealCommutator I K := by
  refine le_antisymm ?_ (sup_le (idealCommutator_mono le_rfl le_sup_left)
    (idealCommutator_mono le_rfl le_sup_right))
  set L := idealCommutator I J ⊔ idealCommutator I K
  have hIJ : idealCommutator I J ≤ L := le_sup_left
  have hIK : idealCommutator I K ≤ L := le_sup_right
  rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
  refine ⟨fun u hu x hx ↦ ?_, fun x hx u hu ↦ ?_, fun u hu x hx ↦ ?_⟩
  · obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_add.mp (Ideal.coe_sup_add J K ▸ hx)
    rw [star_add u v w, sub_eq_add_neg, add_assoc]
    have h1 : star u v ∈ L := @hIJ _ (star_mem_idealCommutator_left hu hv)
    have h2 : v + star u w + -v ∈ L :=
      L.add_conj_mem (@hIK _ (star_mem_idealCommutator_left hu hw)) v
    have hsum : star u v + (v + star u w + -v) = star u v + v + (star u w + -v) := by
      simp only [add_assoc]
    exact hsum ▸ L.add_mem' h1 h2
  · obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_mul.mp (Ideal.coe_sup_mul J K ▸ hx)
    have hwu : star w u ∈ L := @hIK _ (star_mem_idealCommutator_right hu hw)
    have hvu : star v u ∈ L := @hIJ _ (star_mem_idealCommutator_right hu hv)
    rw [mul_star v w u]
    exact L.add_mem' (L.add_mem' (L.star_mem_left v hwu) hwu) hvu
  · obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_add.mp (Ideal.coe_sup_add J K ▸ hx)
    have hcomm : u + (v + w) - u - (v + w) =
        (u + v - u - v) + (v + (u + w - u - w) + -v) := by
      simp [sub_eq_add_neg, neg_add_rev, add_assoc]
    rw [hcomm]
    exact L.add_mem' (@hIJ _ (addComm_mem_idealCommutator hu hv))
      (L.add_conj_mem (@hIK _ (addComm_mem_idealCommutator hu hw)) v)

/-- **Left binary join distributivity of `idealCommutator`**:
$[I \sqcup J, K]^A = [I, K]^A \sqcup [J, K]^A$. -/
theorem idealCommutator_sup_left (I J K : Ideal A) :
    idealCommutator (I ⊔ J) K = idealCommutator I K ⊔ idealCommutator J K := by
  rw [idealCommutator_symm, idealCommutator_sup_right, idealCommutator_symm K I,
    idealCommutator_symm K J]

private lemma idealCommutator_finset_sup_left {ι : Type*} (s : Finset ι)
    (f : ι → Ideal A) (J : Ideal A) :
    idealCommutator (s.sup f) J = s.sup (fun i ↦ idealCommutator (f i) J) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, idealCommutator_sup_left, ih]

private lemma mem_sSup_ideal_iff_exists_finset (𝒮 : Set (Ideal A)) (a : A) :
    a ∈ sSup 𝒮 ↔ ∃ F : Finset (Ideal A), (F : Set (Ideal A)) ⊆ 𝒮 ∧ a ∈ F.sup id := by
  classical
  let U : Ideal A :=
    { carrier := {x : A | ∃ F : Finset (Ideal A), (F : Set (Ideal A)) ⊆ 𝒮 ∧ x ∈ F.sup id}
      zero_mem' := ⟨∅, by simp, zero_mem _⟩
      add_mem' := fun ⟨F₁, h₁, hx₁⟩ ⟨F₂, h₂, hx₂⟩ ↦
        ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂, by
          rw [Finset.sup_union]
          exact add_mem (le_sup_left (a := F₁.sup id) hx₁) (le_sup_right (b := F₂.sup id) hx₂)⟩
      neg_mem' := fun ⟨F, hF, hx⟩ ↦ ⟨F, hF, neg_mem hx⟩
      mul_mem' := fun ⟨F₁, h₁, hx₁⟩ ⟨F₂, h₂, hx₂⟩ ↦
        ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂, by
          rw [Finset.sup_union]
          exact mul_mem (le_sup_left (a := F₁.sup id) hx₁) (le_sup_right (b := F₂.sup id) hx₂)⟩
      inv_mem' := fun ⟨F, hF, hx⟩ ↦ ⟨F, hF, inv_mem hx⟩
      add_normal' := fun _ ⟨F, hF, hn⟩ g ↦ ⟨F, hF, (F.sup id).add_conj_mem hn g⟩
      lambda_mem' := fun g _ ⟨F, hF, hx⟩ ↦ ⟨F, hF, (F.sup id).lambdaFun_mem g hx⟩
      star_right_mem' := fun _ ⟨F, hF, hu⟩ g ↦ ⟨F, hF, (F.sup id).star_mem_right hu g⟩ }
  have hU_eq : sSup 𝒮 = U := by
    refine le_antisymm (sSup_le fun X hX x hx ↦
      ⟨{X}, by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hX, by simpa⟩)
      (fun x ⟨F, hF, hx⟩ ↦ ?_)
    exact (Finset.sup_le fun X hX ↦ le_sSup (hF hX)) hx
  exact SetLike.ext_iff.mp hU_eq a

/-- **Arbitrary left `sSup` distributivity of `idealCommutator`** (no finiteness assumptions). -/
theorem idealCommutator_sSup_left (𝒮 : Set (Ideal A)) (J : Ideal A) :
    idealCommutator (sSup 𝒮) J = ⨆ X ∈ 𝒮, idealCommutator X J := by
  refine le_antisymm ?_ (iSup₂_le fun X hX ↦ idealCommutator_mono (le_sSup hX) le_rfl)
  set L := ⨆ X ∈ 𝒮, idealCommutator X J
  rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
  have hF_le : ∀ (F : Finset (Ideal A)), (F : Set (Ideal A)) ⊆ 𝒮 →
      idealCommutator (F.sup id) J ≤ L := fun F hF ↦ by
    rw [idealCommutator_finset_sup_left]
    exact Finset.sup_le fun X hX ↦ le_iSup₂_of_le X (hF hX) le_rfl
  refine ⟨fun x hx y hy ↦ ?_, fun y hy x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨F, hF, hxF⟩ := (mem_sSup_ideal_iff_exists_finset 𝒮 x).mp hx
    exact hF_le F hF (star_mem_idealCommutator_left hxF hy)
  · obtain ⟨F, hF, hxF⟩ := (mem_sSup_ideal_iff_exists_finset 𝒮 x).mp hx
    exact hF_le F hF (star_mem_idealCommutator_right hxF hy)
  · obtain ⟨F, hF, hxF⟩ := (mem_sSup_ideal_iff_exists_finset 𝒮 x).mp hx
    exact hF_le F hF (addComm_mem_idealCommutator hxF hy)

/-- **Arbitrary right `sSup` distributivity of `idealCommutator`** (no finiteness assumptions). -/
theorem idealCommutator_sSup_right (I : Ideal A) (𝒮 : Set (Ideal A)) :
    idealCommutator I (sSup 𝒮) = ⨆ X ∈ 𝒮, idealCommutator I X := by
  rw [idealCommutator_symm, idealCommutator_sSup_left]
  simp_rw [idealCommutator_symm _ I]

/-- **Socle factor duality**: for ideals $I, J$ of $A$, $I / J \le \mathrm{Soc}(A / J)$ if and only
if $I \ast A \le J_+$ and $[I, A]_+ \le J_+$. -/
theorem map_quotient_le_socle_iff (I J : Ideal A) :
    I.map (Ideal.Quotient.mk_surjective J) ≤ socle (A ⧸ J.toAddSubgroup) ↔
      starSubgroup (I : Set A) Set.univ ≤ J.toAddSubgroup ∧
        addCommSubgroup (I : Set A) Set.univ ≤ J.toAddSubgroup := by
  let q := Ideal.Quotient.mk J
  rw [ideal_map_le_iff_le_comap, starSubgroup_le_iff, addCommSubgroup_le_iff]
  constructor
  · intro h
    refine ⟨fun u hu b _ ↦ ?_, fun u hu b _ ↦ ?_⟩
    · have hs := (mem_socle_iff_star_eq_zero.mp (h hu)).1 (q b)
      rwa [← q.map_star, Ideal.Quotient.mk_eq_zero_iff] at hs
    · have hc := (mem_socle_iff_star_eq_zero.mp (h hu)).2 (q b)
      rwa [← q.map_add, ← q.map_sub, ← q.map_sub, Ideal.Quotient.mk_eq_zero_iff] at hc
  · rintro ⟨hstar, hcomm⟩ u hu
    change q u ∈ socle (A ⧸ J.toAddSubgroup)
    rw [mem_socle_iff_star_eq_zero]
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective J y
      rw [← q.map_star, Ideal.Quotient.mk_eq_zero_iff]; exact hstar u hu b (Set.mem_univ b)
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective J y
      rw [← q.map_add, ← q.map_sub, ← q.map_sub, Ideal.Quotient.mk_eq_zero_iff]
      exact hcomm u hu b (Set.mem_univ b)

/-- **Central factor duality**: for ideals $I, J$ of $A$, $I / J \le \zeta(A / J)$ if and only if
$[I, A]^A \le J$. -/
theorem map_quotient_le_center_iff (I J : Ideal A) :
    I.map (Ideal.Quotient.mk_surjective J) ≤ center (A ⧸ J.toAddSubgroup) ↔
      idealCommutator I ⊤ ≤ J := by
  let q := Ideal.Quotient.mk J
  rw [ideal_map_le_iff_le_comap, idealCommutator_le_iff, starSubgroup_le_iff,
    starSubgroup_le_iff, addCommSubgroup_le_iff]
  constructor
  · intro h
    refine ⟨fun u hu b _ ↦ ?_, fun b _ u hu ↦ ?_, fun u hu b _ ↦ ?_⟩
    · have h1 := (mem_center_iff_star_eq_zero.mp (h hu)).1 (q b)
      rwa [← q.map_star, Ideal.Quotient.mk_eq_zero_iff] at h1
    · have h2 := (mem_center_iff_star_eq_zero.mp (h hu)).2.1 (q b)
      rwa [← q.map_star, Ideal.Quotient.mk_eq_zero_iff] at h2
    · have h3 := (mem_center_iff_star_eq_zero.mp (h hu)).2.2 (q b)
      rwa [← q.map_add, ← q.map_sub, ← q.map_sub, Ideal.Quotient.mk_eq_zero_iff] at h3
  · rintro ⟨h1, h2, h3⟩ u hu
    change q u ∈ center (A ⧸ J.toAddSubgroup)
    rw [mem_center_iff_star_eq_zero]
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective J y
      rw [← q.map_star, Ideal.Quotient.mk_eq_zero_iff]; exact h1 u hu b (Ideal.mem_top b)
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective J y
      rw [← q.map_star, Ideal.Quotient.mk_eq_zero_iff]; exact h2 b (Ideal.mem_top b) u hu
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective J y
      rw [← q.map_add, ← q.map_sub, ← q.map_sub, Ideal.Quotient.mk_eq_zero_iff]
      exact h3 u hu b (Ideal.mem_top b)

variable (A) in
/-- The **descending central series** `lowerCentralSeries A n : Ideal A` ($0$-indexed so that
`lowerCentralSeries A n` represents $\Gamma_{n+1}(A)$), defined recursively by
`lowerCentralSeries A 0 = ⊤` ($\Gamma_1(A) = A$) and
`lowerCentralSeries A (n + 1) = idealCommutator (lowerCentralSeries A n) ⊤`
($\Gamma_{n+2}(A) = [\Gamma_{n+1}(A), A]^A$). -/
def lowerCentralSeries : ℕ → Ideal A
  | 0 => ⊤
  | n + 1 => idealCommutator (lowerCentralSeries n) ⊤

/-- The $0$-th term of `lowerCentralSeries` is `⊤`. -/
@[simp, grind =] theorem lowerCentralSeries_zero : lowerCentralSeries A 0 = ⊤ := rfl

/-- The $(n + 1)$-th term of `lowerCentralSeries` is
`idealCommutator (lowerCentralSeries A n) ⊤`. -/
@[simp, grind =] theorem lowerCentralSeries_succ (n : ℕ) :
    lowerCentralSeries A (n + 1) = idealCommutator (lowerCentralSeries A n) ⊤ := rfl

/-- Antitonicity of `lowerCentralSeries`: $m \le n \implies \Gamma_{n+1}(A) \le \Gamma_{m+1}(A)$. -/
theorem lowerCentralSeries_antitone : Antitone (lowerCentralSeries A) :=
  antitone_nat_of_succ_le fun n ↦ idealCommutator_le_left (lowerCentralSeries A n) ⊤

/-- Surjective skew left brace homomorphisms preserve `lowerCentralSeries`. -/
theorem map_lowerCentralSeries {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) (n : ℕ) :
    (lowerCentralSeries A n).map hf = lowerCentralSeries B n := by
  have htop : (⊤ : Ideal A).map hf = ⊤ := by
    rw [eq_top_iff]; intro b _; obtain ⟨a, rfl⟩ := hf b; exact ⟨a, Ideal.mem_top a, rfl⟩
  induction n with
  | zero => exact htop
  | succ n ih => rw [lowerCentralSeries_succ, map_idealCommutator hf, ih, htop]; rfl

/-- For every $n \in \mathbb{N}$, $A^{n+1} \le \Gamma_{n+1}(A)$. -/
theorem leftPower_le_lowerCentralSeries (n : ℕ) :
    leftPower A n ≤ (lowerCentralSeries A n).toSubbrace := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    change (leftPower A (n + 1)).toAddSubgroup ≤ (lowerCentralSeries A (n + 1)).toAddSubgroup
    rw [toAddSubgroup_leftPower_succ, lowerCentralSeries_succ]
    have h1 : starSubgroup (Set.univ : Set A) (leftPower A n) ≤
        starSubgroup ((⊤ : Ideal A) : Set A) (lowerCentralSeries A n) :=
      starSubgroup_mono Set.Subset.rfl ih
    exact h1.trans
      (idealCommutator_le_iff.mp (le_refl (idealCommutator (lowerCentralSeries A n) ⊤))).2.1

/-- For every $n \in \mathbb{N}$, $A^{(n+1)} \le \Gamma_{n+1}(A)$. -/
theorem rightPower_le_lowerCentralSeries (n : ℕ) :
    rightPower A n ≤ lowerCentralSeries A n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    change (rightPower A (n + 1)).toAddSubgroup ≤ (lowerCentralSeries A (n + 1)).toAddSubgroup
    rw [toAddSubgroup_rightPower_succ, lowerCentralSeries_succ]
    have h1 : starSubgroup (rightPower A n : Set A) Set.univ ≤
        starSubgroup (lowerCentralSeries A n : Set A) ((⊤ : Ideal A) : Set A) :=
      starSubgroup_mono ih Set.Subset.rfl
    exact h1.trans
      (idealCommutator_le_iff.mp (le_refl (idealCommutator (lowerCentralSeries A n) ⊤))).1

/-- **Descending-ascending central duality** (step form):
$\Gamma_{k+1}(A) \le \zeta_{m+1}(A) \iff \Gamma_{k+2}(A) \le \zeta_m(A)$. -/
theorem lowerCentralSeries_le_upperCentralSeries_iff (k m : ℕ) :
    lowerCentralSeries A k ≤ upperCentralSeries A (m + 1) ↔
      lowerCentralSeries A (k + 1) ≤ upperCentralSeries A m := by
  rw [upperCentralSeries_succ, ← ideal_map_le_iff_le_comap (Ideal.Quotient.mk_surjective _),
    map_quotient_le_center_iff, lowerCentralSeries_succ]

/-- **Descending-ascending central duality** (global termination):
$\zeta_n(A) = \top \iff \Gamma_{n+1}(A) = \bot$ for every $n \in \mathbb{N}$. -/
theorem upperCentralSeries_eq_top_iff_lowerCentralSeries_eq_bot (n : ℕ) :
    upperCentralSeries A n = ⊤ ↔ lowerCentralSeries A n = ⊥ := by
  suffices h : ∀ k m : ℕ,
      lowerCentralSeries A k ≤ upperCentralSeries A m ↔ lowerCentralSeries A (k + m) = ⊥ by
    rw [← top_le_iff, ← lowerCentralSeries_zero (A := A), h 0 n, Nat.zero_add]
  intro k m
  induction m generalizing k with
  | zero => rw [upperCentralSeries_zero, Nat.add_zero, le_bot_iff]
  | succ m ih =>
    rw [lowerCentralSeries_le_upperCentralSeries_iff, ih (k + 1), Nat.add_right_comm k 1 m,
      Nat.add_assoc]

/-- Characterization of central nilpotency via vanishing of `lowerCentralSeries`. -/
theorem isCentrallyNilpotent_iff_lowerCentralSeries :
    IsCentrallyNilpotent A ↔ ∃ n : ℕ, lowerCentralSeries A n = ⊥ := by
  rw [isCentrallyNilpotent_iff]
  exact exists_congr upperCentralSeries_eq_top_iff_lowerCentralSeries_eq_bot

end IdealCommutator

/-! ### 2. Ideal Centralizer and Factor Centralizer -/

namespace Ideal

section Centralizers

variable {A : Type*} [SkewLeftBrace A]

/-- The **centralizer** $C_A(I)$ (`I.centralizer : Ideal A`) of an ideal $I$ in $A$, defined as the
join of all ideals $X$ of $A$ satisfying $[X, I]^A = \bot$. -/
noncomputable def centralizer (I : Ideal A) : Ideal A :=
  sSup {X : Ideal A | idealCommutator X I = ⊥}

/-- Definitional expansion of `Ideal.centralizer`. -/
theorem centralizer_def (I : Ideal A) :
    centralizer I = sSup {X : Ideal A | idealCommutator X I = ⊥} := rfl

/-- The centralizer $C_A(I)$ commutes ideal-theoretically with $I$: $[C_A(I), I]^A = \bot$. -/
@[simp, grind =]
theorem idealCommutator_centralizer_eq_bot (I : Ideal A) :
    idealCommutator (centralizer I) I = ⊥ := by
  rw [centralizer_def, idealCommutator_sSup_left, iSup_eq_bot]
  intro X
  rw [iSup_eq_bot]
  exact id

/-- Universal property of `Ideal.centralizer`: $X \le C_A(I) \iff [X, I]^A = \bot$. -/
@[simp, grind =]
theorem le_centralizer_iff {X I : Ideal A} :
    X ≤ centralizer I ↔ idealCommutator X I = ⊥ :=
  ⟨fun h ↦
    le_bot_iff.mp ((idealCommutator_mono h le_rfl).trans (idealCommutator_centralizer_eq_bot I).le),
   fun h ↦ le_sSup h⟩

/-- The **centralizer of a factor** $C_A(I / J)$ (`Ideal.factorCentralizer I J : Ideal A`), defined
as the join of all ideals $X$ of $A$ satisfying $[X, I]^A \le J$. -/
noncomputable def factorCentralizer (I J : Ideal A) : Ideal A :=
  sSup {X : Ideal A | idealCommutator X I ≤ J}

/-- Definitional expansion of `Ideal.factorCentralizer`. -/
theorem factorCentralizer_def (I J : Ideal A) :
    factorCentralizer I J = sSup {X : Ideal A | idealCommutator X I ≤ J} := rfl

/-- $[C_A(I / J), I]^A \le J$. -/
theorem idealCommutator_factorCentralizer_le (I J : Ideal A) :
    idealCommutator (factorCentralizer I J) I ≤ J := by
  rw [factorCentralizer_def, idealCommutator_sSup_left]
  exact iSup₂_le fun _ hX ↦ hX

/-- Universal property of `Ideal.factorCentralizer`:
$X \le C_A(I / J) \iff [X, I]^A \le J$. -/
@[simp, grind =]
theorem le_factorCentralizer_iff {X I J : Ideal A} :
    X ≤ factorCentralizer I J ↔ idealCommutator X I ≤ J :=
  ⟨fun h ↦ (idealCommutator_mono h le_rfl).trans (idealCommutator_factorCentralizer_le I J),
   fun h ↦ le_sSup h⟩

/-- Every ideal $J$ is contained in $C_A(I / J)$. -/
theorem le_factorCentralizer (I J : Ideal A) : J ≤ factorCentralizer I J :=
  le_factorCentralizer_iff.mpr (idealCommutator_le_left J I)

/-- Quotient identification of `factorCentralizer`:
$C_A(I / J) / J = C_{A / J}((I \sqcup J) / J)$, and in particular $C_{A / J}(I / J)$ when $J \le I$.
-/
theorem factorCentralizer_quotient (I J : Ideal A) :
    (factorCentralizer I J).map (Ideal.Quotient.mk_surjective J) =
      centralizer (I.map (Ideal.Quotient.mk_surjective J)) := by
  let hsurj := Ideal.Quotient.mk_surjective J
  refine le_antisymm ?_ ?_
  · rw [le_centralizer_iff, ← map_idealCommutator hsurj, eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact Ideal.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff J).mpr
      (idealCommutator_factorCentralizer_le I J ha))
  · let K := (centralizer (I.map hsurj)).comap (Ideal.Quotient.mk J)
    have hK_map : K.map hsurj = centralizer (I.map hsurj) :=
      (Ideal.quotientOrderIso J).left_inv _
    have hK_le : K ≤ factorCentralizer I J := by
      rw [le_factorCentralizer_iff]
      intro a ha
      have hmem : Ideal.Quotient.mk J a ∈ (idealCommutator K I).map hsurj := ⟨a, ha, rfl⟩
      rwa [map_idealCommutator hsurj, hK_map, idealCommutator_centralizer_eq_bot, Ideal.mem_bot,
        Ideal.Quotient.mk_eq_zero_iff] at hmem
    rw [← hK_map]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, hK_le ha, rfl⟩

end Centralizers

end Ideal

/-! ### 3. Global Nilpotency Equivalences and Closure Properties -/

section GlobalNilpotency

universe u

variable {A : Type u} [SkewLeftBrace A]

private lemma addLowerCentralSeries_le_extRightSeries (n : ℕ) :
    (⊤ : Subgroup (Multiplicative A)).lowerCentralSeries n ≤
      (extRightSeries (Set.univ : Set A) Set.univ n).toSubgroup := by
  induction n with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, extRightSeries_zero, AddSubgroup.closure_univ]
    exact le_rfl
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y _
    have hx' : x.toAdd ∈ extRightSeries (Set.univ : Set A) Set.univ n := ih hx
    have hm : x.toAdd + y.toAdd - x.toAdd - y.toAdd ∈
        extRightSeries (Set.univ : Set A) Set.univ (n + 1) := by
      rw [extRightSeries_succ]
      exact AddSubgroup.mem_sup_right (addComm_mem_addCommSubgroup hx' (Set.mem_univ y.toAdd))
    change (x * y * x⁻¹ * y⁻¹).toAdd ∈ extRightSeries (Set.univ : Set A) Set.univ (n + 1)
    simpa [sub_eq_add_neg, add_assoc] using hm

/-- **Global characterization of socle nilpotency** (no finiteness assumptions):
a skew left brace $A$ is socle nilpotent if and only if $A$ is right nilpotent and $(A, +)$ is
nilpotent (`Group.IsNilpotent (Multiplicative A)`). -/
theorem isSocleNilpotent_iff_isRightNilpotent_and_isNilpotent :
    IsSocleNilpotent A ↔ IsRightNilpotent A ∧ Group.IsNilpotent (Multiplicative A) := by
  constructor
  · intro hA
    obtain ⟨n, hn⟩ := isSocleNilpotent_iff_extRightSeries.mp hA
    refine ⟨isRightNilpotent_iff_rightSeries.mpr
      ⟨n, le_bot_iff.mp (hn ▸ rightSeries_le_extRightSeries _ _ n)⟩, ?_⟩
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨n, le_bot_iff.mp ?_⟩
    have hle := addLowerCentralSeries_le_extRightSeries (A := A) n
    rwa [hn, map_bot] at hle
  · rintro ⟨hR, hN⟩
    obtain ⟨r, hr⟩ := (isRightNilpotent_iff A).mp hR
    suffices h : ∀ (m : ℕ) (B : Type u) [SkewLeftBrace B],
        rightPower B m = ⊥ → Group.IsNilpotent (Multiplicative B) → IsSocleNilpotent B from
      h r A hr hN
    intro m
    induction m with
    | zero =>
      intro B _ h0 _
      refine ⟨0, ?_⟩
      rw [upperSocleSeries_zero, eq_comm]
      rwa [rightPower_zero] at h0
    | succ m ih =>
      intro B _ hm hnilB
      obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnilB
      let I : Ideal B := rightPower B m
      have hI_star : ∀ u ∈ I, ∀ b : B, star u b = 0 := fun u hu b ↦ by
        have hm' : starSubgroup (I : Set B) Set.univ = ⊥ := by
          rw [← toAddSubgroup_rightPower_succ, hm, Ideal.toAddSubgroup_bot]
        exact AddSubgroup.mem_bot.mp (hm' ▸ star_mem_starSubgroup hu (Set.mem_univ b))
      let chain : ℕ → AddSubgroup B :=
        Nat.rec I.toAddSubgroup fun _ H ↦ addCommSubgroup (H : Set B) Set.univ
      have hchain_le_I : ∀ j : ℕ, chain j ≤ I.toAddSubgroup := fun j ↦ by
        induction j with
        | zero => exact le_rfl
        | succ j ihj =>
          refine addCommSubgroup_le_iff.mpr fun x hx b _ ↦ ?_
          have hconj : b + (-x) + -b ∈ I := I.add_conj_mem (neg_mem (ihj hx)) b
          have heq : x + b - x - b = x + (b + (-x) + -b) := by simp [sub_eq_add_neg, add_assoc]
          exact heq ▸ add_mem (ihj hx) hconj
      have hchain_le_lcs : ∀ j : ℕ,
          (chain j).toSubgroup ≤
            (⊤ : Subgroup (Multiplicative B)).lowerCentralSeries j := fun j ↦ by
        induction j with
        | zero => exact le_top
        | succ j ihj =>
          change ⁅Subgroup.closure ((chain j).toSubgroup : Set (Multiplicative B)),
            Subgroup.closure (Set.univ : Set (Multiplicative B))⁆ ≤ _
          rw [Subgroup.closure_eq, Subgroup.closure_univ,
            Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mono ihj le_rfl
      have hchain_c : chain c = ⊥ := by
        apply AddSubgroup.toSubgroup.injective
        rw [map_bot]
        exact le_bot_iff.mp (hc ▸ hchain_le_lcs c)
      have hchain_soc : ∀ k ≤ c, chain (c - k) ≤ (upperSocleSeries B k).toAddSubgroup := by
        intro k hk
        induction k with
        | zero => rw [Nat.sub_zero, hchain_c, upperSocleSeries_zero, Ideal.toAddSubgroup_bot]
        | succ k ihk =>
          have hk_le : k ≤ c := Nat.le_of_succ_le hk
          have hsub : c - (k + 1) + 1 = c - k := by omega
          intro x hx
          rw [Ideal.mem_toAddSubgroup, mem_upperSocleSeries_succ_iff]
          refine ⟨fun b ↦ ?_, fun b ↦ ihk hk_le ?_⟩
          · rw [hI_star x (hchain_le_I _ hx) b]; exact zero_mem _
          · rw [← hsub]; exact addComm_mem_addCommSubgroup hx (Set.mem_univ b)
      have hI_le_soc : I ≤ upperSocleSeries B c := by
        change I.toAddSubgroup ≤ (upperSocleSeries B c).toAddSubgroup
        simpa [chain] using hchain_soc c le_rfl
      let S := upperSocleSeries B c
      let Q : Type u := B ⧸ S.toAddSubgroup
      let q := Ideal.Quotient.mk S
      have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective S
      have hQ_right : rightPower Q m = ⊥ := by
        apply Ideal.toAddSubgroup_injective
        rw [toAddSubgroup_rightPower, Ideal.toAddSubgroup_bot]
        have hbot : rightSeries (⇑q '' (Set.univ : Set B)) Set.univ m = ⊥ := by
          rw [← map_rightSeries_univ hq_surj, ← toAddSubgroup_rightPower, eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          exact AddSubgroup.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff S).mpr (hI_le_soc hx))
        rwa [Set.image_univ_of_surjective hq_surj] at hbot
      let qMul : Multiplicative B →* Multiplicative Q :=
        { toFun := fun x ↦ Multiplicative.ofAdd (q x.toAdd)
          map_one' := by change Multiplicative.ofAdd (q 0) = 1; rw [q.map_zero]; rfl
          map_mul' := fun x y ↦ by
            change Multiplicative.ofAdd (q (x.toAdd + y.toAdd)) = _
            rw [q.map_add, ofAdd_add] }
      have hqMul_surj : Function.Surjective qMul := fun y ↦ by
        obtain ⟨x, hx⟩ := hq_surj y.toAdd
        exact ⟨Multiplicative.ofAdd x, by change Multiplicative.ofAdd (q x) = y; rw [hx]; rfl⟩
      have hQ_nil : Group.IsNilpotent (Multiplicative Q) :=
        Group.nilpotent_of_surjective qMul hqMul_surj
      obtain ⟨d, hd⟩ := isSocleNilpotent_iff_extRightSeries.mp (ih Q hQ_right hQ_nil)
      refine (isSocleNilpotent_iff B).mpr ⟨c + d, eq_top_iff.mpr ?_⟩
      have hext_le : extRightSeries (Set.univ : Set B) Set.univ d ≤ S.toAddSubgroup := by
        intro x hx
        have hmap : q x ∈ (extRightSeries (Set.univ : Set B) Set.univ d).map q.toAddMonoidHom :=
          AddSubgroup.mem_map_of_mem _ hx
        rw [map_extRightSeries_univ hq_surj, Set.image_univ_of_surjective hq_surj, hd] at hmap
        exact (Ideal.Quotient.mk_eq_zero_iff S).mp (AddSubgroup.mem_bot.mp hmap)
      rw [extRightSeries_le_upperSocleSeries_iff, AddSubgroup.closure_univ] at hext_le
      intro x _
      exact hext_le (AddSubgroup.mem_top x)

/-- **Global characterization of central nilpotency** (no finiteness assumptions):
a skew left brace $A$ is centrally nilpotent if and only if $A$ is both socle nilpotent and left
nilpotent. -/
theorem isCentrallyNilpotent_iff_isSocleNilpotent_and_isLeftNilpotent :
    IsCentrallyNilpotent A ↔ IsSocleNilpotent A ∧ IsLeftNilpotent A := by
  constructor
  · intro hA
    obtain ⟨n, hn⟩ := isCentrallyNilpotent_iff_lowerCentralSeries.mp hA
    refine ⟨inferInstance, (isLeftNilpotent_iff A).mpr ⟨n, le_bot_iff.mp ?_⟩⟩
    have hle := leftPower_le_lowerCentralSeries (A := A) n
    rwa [hn, Ideal.toSubbrace_bot] at hle
  · rintro ⟨hS, hL⟩
    obtain ⟨s, hs⟩ := (isSocleNilpotent_iff A).mp hS
    suffices h : ∀ (m : ℕ) (B : Type u) [SkewLeftBrace B],
        upperSocleSeries B m = ⊤ → IsLeftNilpotent B → IsCentrallyNilpotent B from
      h s A hs hL
    intro m
    induction m with
    | zero =>
      intro B _ h0 _
      exact ⟨0, by rwa [upperCentralSeries_zero, ← upperSocleSeries_zero]⟩
    | succ m ih =>
      intro B _ hm hLB
      let S := socle B
      let Q : Type u := B ⧸ S.toAddSubgroup
      let q := Ideal.Quotient.mk S
      have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective S
      have hQ_soc : upperSocleSeries Q m = ⊤ := by
        have hm' : AddSubgroup.closure (Set.univ : Set B) ≤
            (upperSocleSeries B (1 + m)).toAddSubgroup := by
          rw [Nat.add_comm 1 m, hm, Ideal.toAddSubgroup_top, AddSubgroup.closure_univ]
        rw [← extRightSeries_le_upperSocleSeries_iff, upperSocleSeries_one] at hm'
        have hbot : extRightSeries (⇑q '' (Set.univ : Set B)) Set.univ m = ⊥ := by
          rw [← map_extRightSeries_univ hq_surj, eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          exact AddSubgroup.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff S).mpr (hm' hx))
        rw [Set.image_univ_of_surjective hq_surj,
          extRightSeries_eq_bot_iff_subset_upperSocleSeries] at hbot
        exact eq_top_iff.mpr fun y _ ↦ hbot (Set.mem_univ y)
      have hQ_cent : IsCentrallyNilpotent Q := ih Q hQ_soc inferInstance
      obtain ⟨r, hr⟩ := isCentrallyNilpotent_iff_lowerCentralSeries.mp hQ_cent
      have hlcs_le_S : lowerCentralSeries B r ≤ S := by
        intro x hx
        have hmap : q x ∈ (lowerCentralSeries B r).map hq_surj := ⟨x, hx, rfl⟩
        rwa [map_lowerCentralSeries hq_surj, hr, Ideal.mem_bot,
          Ideal.Quotient.mk_eq_zero_iff] at hmap
      obtain ⟨l, hl⟩ := isLeftNilpotent_iff_leftSeries.mp hLB
      have hC_le_S : ∀ k : ℕ, leftSeries Set.univ (S : Set B) k ≤ S.toAddSubgroup := fun k ↦ by
        induction k with
        | zero => rw [leftSeries_zero, AddSubgroup.closure_le]; exact Set.Subset.rfl
        | succ k ihk =>
          exact (starSubgroup_mono Set.Subset.rfl ihk).trans
            (starSubgroup_le_iff.mpr fun a _ u hu ↦ S.star_mem_left a hu)
      have hC_l : leftSeries Set.univ (S : Set B) l = ⊥ :=
        le_bot_iff.mp (hl ▸ leftSeries_mono_right Set.univ (Set.subset_univ _) l)
      have hC_uc : ∀ j ≤ l,
          leftSeries Set.univ (S : Set B) (l - j) ≤ (upperCentralSeries B j).toAddSubgroup := by
        intro j hj
        induction j with
        | zero => rw [Nat.sub_zero, hC_l, upperCentralSeries_zero, Ideal.toAddSubgroup_bot]
        | succ j ihj =>
          have hj_le : j ≤ l := Nat.le_of_succ_le hj
          have hsub : l - (j + 1) + 1 = l - j := by omega
          intro x hx
          have hxS := mem_socle_iff_star_eq_zero.mp (hC_le_S _ hx)
          rw [Ideal.mem_toAddSubgroup, mem_upperCentralSeries_succ_iff]
          refine ⟨fun b ↦ ?_, fun b ↦ ihj hj_le ?_, fun b ↦ ?_⟩
          · rw [hxS.1 b]; exact zero_mem _
          · rw [← hsub]; exact star_mem_starSubgroup (Set.mem_univ b) hx
          · rw [hxS.2 b]; exact zero_mem _
      have hS_le_uc : S ≤ upperCentralSeries B l := by
        have h0 := hC_uc l le_rfl
        rw [Nat.sub_self, leftSeries_zero, AddSubgroup.closure_le] at h0
        exact h0
      have hlcs_le_uc : lowerCentralSeries B r ≤ upperCentralSeries B l := hlcs_le_S.trans hS_le_uc
      have hlcs_bot : lowerCentralSeries B (r + l) = ⊥ := by
        suffices hstep : ∀ k d : ℕ,
            lowerCentralSeries B k ≤ upperCentralSeries B d → lowerCentralSeries B (k + d) = ⊥ from
          hstep r l hlcs_le_uc
        intro k d
        induction d generalizing k with
        | zero => intro hle; rw [Nat.add_zero]; exact le_bot_iff.mp hle
        | succ d ihd =>
          intro hle
          rw [lowerCentralSeries_le_upperCentralSeries_iff] at hle
          have hadd : k + (d + 1) = k + 1 + d := by omega
          exact hadd ▸ ihd (k + 1) hle
      exact isCentrallyNilpotent_iff_lowerCentralSeries.mpr ⟨r + l, hlcs_bot⟩

/-- Three-way characterization of `IsCentrallyNilpotent A` via left nilpotency, right nilpotency,
and additive nilpotency. -/
theorem isCentrallyNilpotent_iff_isLeftNilpotent_and_isRightNilpotent_and_isNilpotent :
    IsCentrallyNilpotent A ↔
      IsLeftNilpotent A ∧ IsRightNilpotent A ∧ Group.IsNilpotent (Multiplicative A) := by
  rw [isCentrallyNilpotent_iff_isSocleNilpotent_and_isLeftNilpotent,
    isSocleNilpotent_iff_isRightNilpotent_and_isNilpotent]
  tauto

/-- Every centrally nilpotent skew left brace is left nilpotent. -/
instance IsCentrallyNilpotent.toIsLeftNilpotent [hA : IsCentrallyNilpotent A] :
    IsLeftNilpotent A :=
  (isCentrallyNilpotent_iff_isSocleNilpotent_and_isLeftNilpotent.mp hA).2

/-- Every socle nilpotent skew left brace is right nilpotent. -/
instance IsSocleNilpotent.toIsRightNilpotent [hA : IsSocleNilpotent A] :
    IsRightNilpotent A :=
  (isSocleNilpotent_iff_isRightNilpotent_and_isNilpotent.mp hA).1

/-- Every centrally nilpotent skew left brace is right nilpotent. -/
instance IsCentrallyNilpotent.toIsRightNilpotent [IsCentrallyNilpotent A] :
    IsRightNilpotent A := inferInstance

/-- The additive group of a socle nilpotent skew left brace is nilpotent. -/
instance IsSocleNilpotent.isNilpotent_addGroup [hA : IsSocleNilpotent A] :
    Group.IsNilpotent (Multiplicative A) :=
  (isSocleNilpotent_iff_isRightNilpotent_and_isNilpotent.mp hA).2

/-- The additive group of a centrally nilpotent skew left brace is nilpotent. -/
instance IsCentrallyNilpotent.isNilpotent_addGroup [IsCentrallyNilpotent A] :
    Group.IsNilpotent (Multiplicative A) := inferInstance

/-- The multiplicative group $(A, \cdot)$ of a centrally nilpotent skew left brace is nilpotent. -/
instance IsCentrallyNilpotent.isNilpotent_mulGroup [hA : IsCentrallyNilpotent A] :
    Group.IsNilpotent A := by
  obtain ⟨n, hn⟩ := (isCentrallyNilpotent_iff A).mp hA
  have hle : ∀ k : ℕ, (upperCentralSeries A k).toSubgroup ≤ Subgroup.upperCentralSeries A k := by
    intro k
    induction k with
    | zero => rw [Subgroup.upperCentralSeries_zero]; exact le_bot_iff.mpr Ideal.toSubgroup_bot
    | succ k ih =>
      intro a ha
      rw [Subgroup.mem_upperCentralSeries_succ_iff]
      intro g
      apply ih
      let q := Ideal.Quotient.mk (upperCentralSeries A k)
      have hqa : q a ∈ center (A ⧸ (upperCentralSeries A k).toAddSubgroup) := ha
      have hcomm : q a * q g = q g * q a := (mem_center_iff.mp hqa).2.2 (q g)
      have h1 : q (a * g * a⁻¹ * g⁻¹) = 1 := by
        rw [q.map_mul, q.map_mul, q.map_mul, q.map_inv, q.map_inv, hcomm]; group
      exact (Ideal.Quotient.mk_eq_one_iff _).mp h1
  refine (Group.isNilpotent_iff A).mpr ⟨n, top_le_iff.mp ?_⟩
  have htop : (upperCentralSeries A n).toSubgroup = ⊤ := by rw [hn, Ideal.toSubgroup_top]
  exact htop ▸ hle n

/-- Every subbrace of a centrally nilpotent skew left brace is centrally nilpotent. -/
instance instIsCentrallyNilpotentSubtype [IsCentrallyNilpotent A] (S : Subbrace A) :
    IsCentrallyNilpotent S :=
  isCentrallyNilpotent_iff_isSocleNilpotent_and_isLeftNilpotent.mpr ⟨inferInstance, inferInstance⟩

private lemma mem_upperCentralSeries_pi {ι : Type*} {K : ι → Type*} [∀ i, SkewLeftBrace (K i)]
    (n : ℕ) {x : ∀ i, K i} (hx : ∀ i, x i ∈ upperCentralSeries (K i) n) :
    x ∈ upperCentralSeries (∀ i, K i) n := by
  induction n generalizing x with
  | zero =>
    have h0 : x = 0 := funext fun i ↦ Ideal.mem_bot.mp (hx i)
    exact h0 ▸ zero_mem _
  | succ n ih =>
    rw [mem_upperCentralSeries_succ_iff]
    refine ⟨fun b ↦ ih fun i ↦ (mem_upperCentralSeries_succ_iff.mp (hx i)).1 (b i),
      fun b ↦ ih fun i ↦ (mem_upperCentralSeries_succ_iff.mp (hx i)).2.1 (b i),
      fun b ↦ ih fun i ↦ (mem_upperCentralSeries_succ_iff.mp (hx i)).2.2 (b i)⟩

/-- Finite indexed direct products of centrally nilpotent skew left braces are centrally nilpotent.
-/
instance instIsCentrallyNilpotentPi {ι : Type*} [Finite ι] {K : ι → Type*}
    [∀ i, SkewLeftBrace (K i)] [hK : ∀ i, IsCentrallyNilpotent (K i)] :
    IsCentrallyNilpotent (∀ i, K i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose f hf using fun i ↦ (isCentrallyNilpotent_iff (K i)).mp (hK i)
  refine ⟨Finset.univ.sup f, eq_top_iff.mpr fun x _ ↦ mem_upperCentralSeries_pi _ fun i ↦ ?_⟩
  exact upperCentralSeries_mono (Finset.le_sup (Finset.mem_univ i))
    (hf i ▸ Ideal.mem_top (x i))

/-- Binary direct products of centrally nilpotent skew left braces are centrally nilpotent. -/
instance instIsCentrallyNilpotentProd {B : Type*} [SkewLeftBrace B]
    [hA : IsCentrallyNilpotent A] [hB : IsCentrallyNilpotent B] :
    IsCentrallyNilpotent (A × B) := by
  obtain ⟨m, hm⟩ := (isCentrallyNilpotent_iff A).mp hA
  obtain ⟨n, hn⟩ := (isCentrallyNilpotent_iff B).mp hB
  have hpair : ∀ (k : ℕ) (x : A × B),
      x.1 ∈ upperCentralSeries A k → x.2 ∈ upperCentralSeries B k →
        x ∈ upperCentralSeries (A × B) k := by
    intro k
    induction k with
    | zero =>
      intro x hx1 hx2
      have h0 : x = 0 := Prod.ext (Ideal.mem_bot.mp hx1) (Ideal.mem_bot.mp hx2)
      exact h0 ▸ zero_mem _
    | succ k ih =>
      intro x hx1 hx2
      rw [mem_upperCentralSeries_succ_iff]
      refine ⟨fun b ↦ ih _ ((mem_upperCentralSeries_succ_iff.mp hx1).1 b.1)
          ((mem_upperCentralSeries_succ_iff.mp hx2).1 b.2),
        fun b ↦ ih _ ((mem_upperCentralSeries_succ_iff.mp hx1).2.1 b.1)
          ((mem_upperCentralSeries_succ_iff.mp hx2).2.1 b.2),
        fun b ↦ ih _ ((mem_upperCentralSeries_succ_iff.mp hx1).2.2 b.1)
          ((mem_upperCentralSeries_succ_iff.mp hx2).2.2 b.2)⟩
  refine ⟨max m n, eq_top_iff.mpr fun x _ ↦ hpair (max m n) x ?_ ?_⟩
  · exact upperCentralSeries_mono (le_max_left m n) (hm ▸ Ideal.mem_top x.1)
  · exact upperCentralSeries_mono (le_max_right m n) (hn ▸ Ideal.mem_top x.2)

end GlobalNilpotency

/-! ### 4. Hall and Sylow Decompositions of Finite Skew Left Braces -/

section HallSylowDecomposition

/-- If a subgroup of `Multiplicative G` is characteristic, its corresponding additive subgroup of
`G` is characteristic. -/
instance instCharacteristicToAddSubgroup' {G : Type*} [AddGroup G]
    (H : Subgroup (Multiplicative G)) [hH : H.Characteristic] :
    (Subgroup.toAddSubgroup' H).Characteristic := by
  refine AddSubgroup.characteristic_iff_comap_eq.mpr fun φ ↦ ?_
  apply AddSubgroup.toSubgroup.injective
  let ψ : MulAut (Multiplicative G) := (MulAutMultiplicative G).symm φ
  have hfix : H.comap ψ.toMonoidHom = H := Subgroup.characteristic_iff_comap_eq.mp hH ψ
  ext x
  exact SetLike.ext_iff.mp hfix x

/-- In a skew left brace $A$ with nilpotent additive group (e.g. any finite skew left brace of
nilpotent type), the additive $\pi$-core $O_\pi(A, +)$ is characteristic in $(A, +)$ and therefore
defines a canonical strong-left-ideal subbrace `nilpotentHallSubbrace π A`. -/
def nilpotentHallSubbrace (π : Set ℕ) (A : Type*) [SkewLeftBrace A] : Subbrace A :=
  Subbrace.ofCharacteristicAddSubgroup
    (Subgroup.toAddSubgroup' (Subgroup.piCore π (Multiplicative A)))

/-- Definitional expansion of `SkewLeftBrace.nilpotentHallSubbrace`. -/
theorem nilpotentHallSubbrace_def (π : Set ℕ) (A : Type*) [SkewLeftBrace A] :
    nilpotentHallSubbrace π A = Subbrace.ofCharacteristicAddSubgroup
      (Subgroup.toAddSubgroup' (Subgroup.piCore π (Multiplicative A))) := rfl

/-- The additive subgroup underlying `nilpotentHallSubbrace π A` is
`piCore π (Multiplicative A)`. -/
@[simp, grind =]
theorem toSubgroup_toAddSubgroup_nilpotentHallSubbrace (π : Set ℕ) (A : Type*) [SkewLeftBrace A] :
    (nilpotentHallSubbrace π A).toAddSubgroup.toSubgroup =
      Subgroup.piCore π (Multiplicative A) := by
  ext x
  rfl

/-- `nilpotentHallSubbrace π A` is always a strong left ideal of $A$. -/
theorem isStrongLeftIdeal_nilpotentHallSubbrace (π : Set ℕ) (A : Type*) [SkewLeftBrace A] :
    (nilpotentHallSubbrace π A).IsStrongLeftIdeal :=
  Subbrace.isStrongLeftIdeal_ofCharacteristicAddSubgroup _

/-- When $A$ is finite and $(A, +)$ is nilpotent, `nilpotentHallSubbrace π A` is a Hall
$\pi$-subbrace of $A$. -/
theorem isHallPiSubbrace_nilpotentHallSubbrace (π : Set ℕ) (A : Type*) [SkewLeftBrace A]
    [Finite A] [Group.IsNilpotent (Multiplicative A)] :
    (nilpotentHallSubbrace π A).IsHallPiSubbrace π := by
  rw [Subbrace.isHallPiSubbrace_iff_addSubgroup_of_finite,
    toSubgroup_toAddSubgroup_nilpotentHallSubbrace]
  exact Subgroup.isHallPiSubgroup_piCore_of_isNilpotent π (Multiplicative A)

/-- Uniqueness: when $A$ is finite and $(A, +)$ is nilpotent, `nilpotentHallSubbrace π A` is the
unique Hall $\pi$-subbrace of $A$. -/
theorem isHallPiSubbrace_iff_eq_nilpotentHallSubbrace {π : Set ℕ} {A : Type*} [SkewLeftBrace A]
    [Finite A] [Group.IsNilpotent (Multiplicative A)] {S : Subbrace A} :
    S.IsHallPiSubbrace π ↔ S = nilpotentHallSubbrace π A := by
  rw [Subbrace.isHallPiSubbrace_iff_addSubgroup_of_finite,
    Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent,
    ← toSubgroup_toAddSubgroup_nilpotentHallSubbrace]
  exact ⟨fun h ↦ Subbrace.toAddSubgroup_injective (AddSubgroup.toSubgroup.injective h),
    fun h ↦ congrArg (fun T : Subbrace A ↦ T.toAddSubgroup.toSubgroup) h⟩

/-- In a finite centrally nilpotent skew left brace $A$, `nilpotentHallSubbrace π A` is a two-sided
ideal whose multiplicative subgroup coincides with $O_\pi(A, \cdot)$. -/
theorem isIdeal_nilpotentHallSubbrace (π : Set ℕ) (A : Type*) [SkewLeftBrace A] [Finite A]
    [IsCentrallyNilpotent A] :
    (nilpotentHallSubbrace π A).IsIdeal := by
  have hhall : (nilpotentHallSubbrace π A).IsHallPiSubbrace π :=
    isHallPiSubbrace_nilpotentHallSubbrace π A
  have hmul : (nilpotentHallSubbrace π A).toSubgroup = Subgroup.piCore π A :=
    Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent.mp
      ((Subbrace.isHallPiSubbrace_iff_subgroup_of_finite π _).mp hhall)
  exact ⟨isStrongLeftIdeal_nilpotentHallSubbrace π A, hmul ▸ inferInstance⟩

/-- The canonical **Hall $\pi$-ideal** `centrallyNilpotentHallIdeal π A : Ideal A` of a finite
centrally nilpotent skew left brace $A$. -/
def centrallyNilpotentHallIdeal (π : Set ℕ) (A : Type*) [SkewLeftBrace A] [Finite A]
    [IsCentrallyNilpotent A] : Ideal A :=
  Ideal.ofSubbrace (nilpotentHallSubbrace π A) (isIdeal_nilpotentHallSubbrace π A)

/-- The underlying subbrace of `centrallyNilpotentHallIdeal π A` is `nilpotentHallSubbrace π A`. -/
@[simp, grind =]
theorem toSubbrace_centrallyNilpotentHallIdeal (π : Set ℕ) (A : Type*) [SkewLeftBrace A]
    [Finite A] [IsCentrallyNilpotent A] :
    (centrallyNilpotentHallIdeal π A).toSubbrace = nilpotentHallSubbrace π A := rfl

/-- The multiplicative subgroup of `centrallyNilpotentHallIdeal π A` is `Subgroup.piCore π A`. -/
@[simp, grind =]
theorem toSubgroup_centrallyNilpotentHallIdeal (π : Set ℕ) (A : Type*) [SkewLeftBrace A]
    [Finite A] [IsCentrallyNilpotent A] :
    (centrallyNilpotentHallIdeal π A).toSubgroup = Subgroup.piCore π A :=
  Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent.mp
    ((Subbrace.isHallPiSubbrace_iff_subgroup_of_finite π _).mp
      (isHallPiSubbrace_nilpotentHallSubbrace π A))

/-- `centrallyNilpotentHallIdeal π A` is a Hall $\pi$-ideal of $A$. -/
theorem isHallPiIdeal_centrallyNilpotentHallIdeal (π : Set ℕ) (A : Type*) [SkewLeftBrace A]
    [Finite A] [IsCentrallyNilpotent A] :
    (centrallyNilpotentHallIdeal π A).IsHallPiIdeal π :=
  isHallPiSubbrace_nilpotentHallSubbrace π A

/-- Every `centrallyNilpotentHallIdeal π A` is centrally nilpotent as a skew left brace. -/
instance instIsCentrallyNilpotentHallIdeal (π : Set ℕ) (A : Type*) [SkewLeftBrace A] [Finite A]
    [IsCentrallyNilpotent A] :
    IsCentrallyNilpotent (centrallyNilpotentHallIdeal π A) :=
  instIsCentrallyNilpotentSubtype (centrallyNilpotentHallIdeal π A).toSubbrace

/-- Elements of disjoint ideals in a skew left brace commute in both $(A, +)$ and $(A, \cdot)$, have
trivial brace product $x \ast y = 0$, and satisfy $x \cdot y = x + y$. -/
theorem disjoint_ideals_commute {A : Type*} [SkewLeftBrace A] {I J : Ideal A}
    (hIJ : Disjoint I J) {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    star x y = 0 ∧ x * y = x + y ∧ Commute x y ∧ AddCommute x y := by
  have hcomm_le : idealCommutator I J = ⊥ :=
    le_bot_iff.mp (hIJ.eq_bot ▸ idealCommutator_le_inf I J)
  have hxy : star x y = 0 :=
    Ideal.mem_bot.mp (hcomm_le ▸ star_mem_idealCommutator_left hx hy)
  have hyx : star y x = 0 :=
    Ideal.mem_bot.mp (hcomm_le ▸ star_mem_idealCommutator_right hx hy)
  have hadd_comm : x + y - x - y = 0 :=
    Ideal.mem_bot.mp (hcomm_le ▸ addComm_mem_idealCommutator hx hy)
  have hac : x + y = y + x :=
    (sub_add_cancel (x + y) x).symm.trans (congrArg (· + x) (sub_eq_zero.mp hadd_comm))
  have hmul_eq : x * y = x + y := by rw [mul_eq_add_star_add, hxy, add_zero]
  have hmul_symm : y * x = y + x := by rw [mul_eq_add_star_add, hyx, add_zero]
  exact ⟨hxy, hmul_eq, hmul_eq.trans (hac.trans hmul_symm.symm), hac⟩

/-- **Canonical binary Hall direct-product decomposition** of a finite centrally nilpotent skew left
brace: $A_\pi \times A_{\pi^c} \simeq A$ as skew left braces. -/
noncomputable def hallProdEquiv (π : Set ℕ) (A : Type*) [SkewLeftBrace A] [Finite A]
    [IsCentrallyNilpotent A] :
    SkewLeftBraceEquiv
      (centrallyNilpotentHallIdeal π A × centrallyNilpotentHallIdeal πᶜ A) A := by
  let I := centrallyNilpotentHallIdeal π A
  let J := centrallyNilpotentHallIdeal πᶜ A
  have hI : I.toSubgroup = Subgroup.piCore π A := toSubgroup_centrallyNilpotentHallIdeal π A
  have hJ : J.toSubgroup = Subgroup.piCore πᶜ A := toSubgroup_centrallyNilpotentHallIdeal πᶜ A
  have hcomp_pi := Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent π A
  have hdisj : Disjoint I J := fun K hKI hKJ x hx ↦ by
    have hmem : x ∈ Subgroup.piCore π A ⊓ Subgroup.piCore πᶜ A := ⟨hI ▸ hKI hx, hJ ▸ hKJ hx⟩
    exact Ideal.mem_bot.mpr (Subgroup.mem_bot.mp (hcomp_pi.disjoint.eq_bot ▸ hmem) ▸ one_eq_zero)
  let mulEqv : (I × J) ≃* A :=
    ((MulEquiv.subgroupCongr hI).prodCongr (MulEquiv.subgroupCongr hJ)).trans
      (Subgroup.piCoreProdComplMulEquiv π A)
  refine SkewLeftBraceEquiv.ofBijective
    { toFun := mulEqv
      map_zero' := by
        change ((0 : I) : A) * ((0 : J) : A) = 0
        simp [← one_eq_zero]
      map_add' := fun p q ↦ by
        rcases p with ⟨x₁, y₁⟩
        rcases q with ⟨x₂, y₂⟩
        change ((x₁ : A) + x₂) * ((y₁ : A) + y₂) = ((x₁ : A) * y₁) + ((x₂ : A) * y₂)
        have hc₁ := disjoint_ideals_commute hdisj x₁.property y₁.property
        have hc₂ := disjoint_ideals_commute hdisj x₂.property y₂.property
        have hc₁₂ := disjoint_ideals_commute hdisj (I.add_mem' x₁.property x₂.property)
            (J.add_mem' y₁.property y₂.property)
        have hc₂₁ := disjoint_ideals_commute hdisj x₂.property y₁.property
        rw [hc₁₂.2.1, hc₁.2.1, hc₂.2.1, add_assoc (x₁ : A), ← add_assoc (x₂ : A),
          hc₂₁.2.2.2.eq, add_assoc (y₁ : A), add_assoc]
      map_one' := _root_.map_one mulEqv
      map_mul' := _root_.map_mul mulEqv }
    mulEqv.bijective

/-- Evaluation of `hallProdEquiv π A` as additive sum `(p.1 : A) + (p.2 : A)`. -/
@[simp, grind =]
theorem hallProdEquiv_apply (π : Set ℕ) {A : Type*} [SkewLeftBrace A] [Finite A]
    [IsCentrallyNilpotent A]
    (p : centrallyNilpotentHallIdeal π A × centrallyNilpotentHallIdeal πᶜ A) :
    hallProdEquiv π A p = (p.1 : A) + (p.2 : A) := by
  have hI : (centrallyNilpotentHallIdeal π A).toSubgroup = Subgroup.piCore π A :=
    toSubgroup_centrallyNilpotentHallIdeal π A
  have hJ : (centrallyNilpotentHallIdeal πᶜ A).toSubgroup = Subgroup.piCore πᶜ A :=
    toSubgroup_centrallyNilpotentHallIdeal πᶜ A
  have hcomp_pi := Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent π A
  have hdisj : Disjoint (centrallyNilpotentHallIdeal π A) (centrallyNilpotentHallIdeal πᶜ A) :=
    fun K hKI hKJ x hx ↦ by
      have hmem : x ∈ Subgroup.piCore π A ⊓ Subgroup.piCore πᶜ A := ⟨hI ▸ hKI hx, hJ ▸ hKJ hx⟩
      exact Ideal.mem_bot.mpr (Subgroup.mem_bot.mp (hcomp_pi.disjoint.eq_bot ▸ hmem) ▸ one_eq_zero)
  exact (disjoint_ideals_commute hdisj p.1.property p.2.property).2.1

/-- The canonical **Sylow $p$-ideal** `sylowIdeal p A` (`centrallyNilpotentHallIdeal {p} A`) of a
finite centrally nilpotent skew left brace $A$. -/
def sylowIdeal (p : ℕ) (A : Type*) [SkewLeftBrace A] [Finite A] [IsCentrallyNilpotent A] :
    Ideal A :=
  centrallyNilpotentHallIdeal {p} A

/-- Definitional expansion of `SkewLeftBrace.sylowIdeal`. -/
theorem sylowIdeal_def (p : ℕ) (A : Type*) [SkewLeftBrace A] [Finite A] [IsCentrallyNilpotent A] :
    sylowIdeal p A = centrallyNilpotentHallIdeal {p} A := rfl

/-- Uniqueness of Sylow $p$-subbraces in a finite centrally nilpotent skew left brace: `sylowIdeal`
is the unique Sylow $p$-subbrace of $A$. -/
theorem isSylowSubbrace_iff_eq_sylowIdeal {p : ℕ} {A : Type*} [SkewLeftBrace A] [Finite A]
    [IsCentrallyNilpotent A] {S : Subbrace A} :
    S.IsSylowSubbrace p ↔ S = (sylowIdeal p A).toSubbrace := by
  rw [Subbrace.isSylowSubbrace_iff, isHallPiSubbrace_iff_eq_nilpotentHallSubbrace, sylowIdeal_def,
    toSubbrace_centrallyNilpotentHallIdeal]

private lemma finset_noncommProd_eq_noncommSum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A : Type*} [SkewLeftBrace A] (I : ι → Ideal A)
    (hdisj : ∀ i ∈ s, Disjoint (I i) (s.erase i |>.sup I))
    (g : ι → A) (hg : ∀ i ∈ s, g i ∈ I i)
    (hmul_comm : (s : Set ι).Pairwise fun i j ↦ Commute (g i) (g j))
    (hadd_comm : (s : Set ι).Pairwise fun i j ↦ AddCommute (g i) (g j)) :
    s.noncommProd g hmul_comm = s.noncommSum g hadd_comm := by
  induction s using Finset.induction with
  | empty => simp [one_eq_zero]
  | insert i s hi ih =>
    have hdisj_s : ∀ j ∈ s, Disjoint (I j) (s.erase j |>.sup I) := fun j hj ↦ by
      refine (hdisj j (Finset.mem_insert_of_mem hj)).mono_right (Finset.sup_mono fun k hk ↦ ?_)
      rw [Finset.mem_erase] at hk ⊢
      exact ⟨hk.1, Finset.mem_insert_of_mem hk.2⟩
    have hg_s : ∀ j ∈ s, g j ∈ I j := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hsum_mem : s.noncommSum g (hadd_comm.mono (Finset.subset_insert i s)) ∈
        ((insert i s).erase i).sup I := by
      rw [Finset.erase_insert hi]
      have hmem_add : ∀ t : Finset ι, (ht : t ⊆ s) →
          t.noncommSum g (hadd_comm.mono (ht.trans (Finset.subset_insert i s))) ∈ t.sup I := by
        intro t
        induction t using Finset.induction with
        | empty => intro _; simp [zero_mem]
        | insert k t hk iht =>
          intro hkt
          rw [Finset.noncommSum_insert_of_notMem _ _ _ _ hk, Finset.sup_insert]
          exact add_mem (le_sup_left (a := I k) (hg_s k (hkt (Finset.mem_insert_self k t))))
            (le_sup_right (b := t.sup I) (iht ((Finset.subset_insert k t).trans hkt)))
      exact hmem_add s Finset.Subset.rfl
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommSum_insert_of_notMem _ _ _ _ hi, ih hdisj_s hg_s]
    exact (disjoint_ideals_commute (hdisj i (Finset.mem_insert_self i s))
      (hg i (Finset.mem_insert_self i s)) hsum_mem).2.1

/-- **Canonical Sylow direct-product decomposition** of a finite centrally nilpotent skew left
brace: $\prod_{p \mid |A|} A_p \simeq A$ as skew left braces. -/
noncomputable def sylowPiEquiv (A : Type*) [SkewLeftBrace A] [Finite A] [IsCentrallyNilpotent A] :
    SkewLeftBraceEquiv (∀ p : (Nat.card A).primeFactors, sylowIdeal p.val A) A := by
  classical
  let ps := (Nat.card A).primeFactors
  let I : ps → Ideal A := fun p ↦ sylowIdeal p.val A
  have hp_prime : ∀ p : ps, p.val.Prime := fun p ↦ Nat.prime_of_mem_primeFactors p.property
  have hI_p : ∀ p : ps, IsPGroup p.val (I p).toSubgroup := fun p ↦ by
    have : Fact p.val.Prime := ⟨hp_prime p⟩
    exact isPiGroup_singleton_iff_isPGroup.mp
      (((Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {p.val} _).mp
        (isHallPiIdeal_centrallyNilpotentHallIdeal {p.val} A)).1)
  have hdisj_pair : Pairwise fun p₁ p₂ : ps ↦ Disjoint (I p₁).toSubgroup (I p₂).toSubgroup := by
    intro p₁ p₂ hne
    have : Fact p₁.val.Prime := ⟨hp_prime p₁⟩
    have : Fact p₂.val.Prime := ⟨hp_prime p₂⟩
    exact IsPGroup.disjoint_of_ne p₁.val p₂.val (Subtype.coe_ne_coe.mpr hne) _ _ (hI_p p₁) (hI_p p₂)
  have hcomm_mul : Pairwise fun p₁ p₂ : ps ↦
      ∀ x y : A, x ∈ (I p₁).toSubgroup → y ∈ (I p₂).toSubgroup → Commute x y :=
    fun p₁ p₂ hne ↦ Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance
      (hdisj_pair hne)
  have hcomm_add : Pairwise fun p₁ p₂ : ps ↦
      ∀ x y : A, x ∈ (I p₁).toAddSubgroup → y ∈ (I p₂).toAddSubgroup → AddCommute x y := by
    intro p₁ p₂ hne x y hx hy
    have hd : Disjoint (I p₁) (I p₂) := fun K h1 h2 z hz ↦ by
      have hm : z ∈ (I p₁).toSubgroup ⊓ (I p₂).toSubgroup := ⟨h1 hz, h2 hz⟩
      exact Ideal.mem_bot.mpr (Subgroup.mem_bot.mp ((hdisj_pair hne).eq_bot ▸ hm) ▸ one_eq_zero)
    exact (disjoint_ideals_commute hd hx hy).2.2.2
  have hdisj_erase : ∀ p ∈ (Finset.univ : Finset ps),
      Disjoint (I p) ((Finset.univ.erase p).sup I) := by
    intro p _
    have hsup_le : (Finset.univ.erase p).sup I ≤
        centrallyNilpotentHallIdeal ({p.val}ᶜ : Set ℕ) A := by
      refine Finset.sup_le fun q hq x hx ↦ ?_
      have hqp : q.val ≠ p.val := Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hq).1
      change x ∈ (centrallyNilpotentHallIdeal ({p.val}ᶜ : Set ℕ) A).toSubgroup
      rw [toSubgroup_centrallyNilpotentHallIdeal]
      have hsub : ({q.val} : Set ℕ) ⊆ ({p.val}ᶜ : Set ℕ) :=
        Set.singleton_subset_iff.mpr (Set.mem_compl_singleton_iff.mpr hqp)
      have hx_core : x ∈ Subgroup.piCore {q.val} A :=
        toSubgroup_centrallyNilpotentHallIdeal {q.val} A ▸ hx
      exact Subgroup.le_piCore_of_isPiGroup
        ((Subgroup.isPiGroup_piCore {q.val} A).mono hsub) hx_core
    have hcomp_pi := Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent {p.val} A
    have hdisj_compl : Disjoint (I p) (centrallyNilpotentHallIdeal ({p.val}ᶜ : Set ℕ) A) :=
      fun K h1 h2 z hz ↦ by
        have hm : z ∈ Subgroup.piCore {p.val} A ⊓ Subgroup.piCore ({p.val}ᶜ : Set ℕ) A :=
          ⟨toSubgroup_centrallyNilpotentHallIdeal {p.val} A ▸ h1 hz,
           toSubgroup_centrallyNilpotentHallIdeal ({p.val}ᶜ : Set ℕ) A ▸ h2 hz⟩
        exact Ideal.mem_bot.mpr (Subgroup.mem_bot.mp (hcomp_pi.disjoint.eq_bot ▸ hm) ▸ one_eq_zero)
    exact hdisj_compl.mono_right hsup_le
  let fMul : (∀ p : ps, (I p).toSubgroup) →* A := Subgroup.noncommPiCoprod hcomm_mul
  let fAdd : (∀ p : ps, (I p).toAddSubgroup) →+ A := AddSubgroup.noncommPiCoprod hcomm_add
  have hfun_eq : ∀ x : ∀ p : ps, I p,
      fMul (fun p ↦ ⟨(x p).val, (x p).property⟩) = fAdd (fun p ↦ ⟨(x p).val, (x p).property⟩) :=
          fun x ↦ by
    rw [Subgroup.noncommPiCoprod_apply, AddSubgroup.noncommPiCoprod_apply]
    exact finset_noncommProd_eq_noncommSum Finset.univ I hdisj_erase
      (fun p ↦ (x p).val) (fun p _ ↦ (x p).property) _ _
  let hom : SkewLeftBraceHom (∀ p : ps, I p) A :=
    { toFun := fun x ↦ fMul (fun p ↦ ⟨(x p).val, (x p).property⟩)
      map_zero' := by rw [hfun_eq]; exact fAdd.map_zero
      map_add' := fun x y ↦ by rw [hfun_eq, hfun_eq, hfun_eq]; exact fAdd.map_add _ _
      map_one' := fMul.map_one
      map_mul' := fun x y ↦ fMul.map_mul _ _ }
  have hbij : Function.Bijective hom := by
    have : Fintype A := Fintype.ofFinite A
    have hbij_mul : Function.Bijective fMul := by
      refine (Nat.bijective_iff_injective_and_card fMul).mpr ⟨?_, ?_⟩
      · refine Subgroup.injective_noncommPiCoprod_of_iSupIndep
          (Subgroup.independent_of_coprime_order hcomm_mul fun p₁ p₂ hne ↦ ?_)
        dsimp only
        have : Fact p₁.val.Prime := ⟨hp_prime p₁⟩
        have : Fact p₂.val.Prime := ⟨hp_prime p₂⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact IsPGroup.coprime_card_of_ne p₁.val p₂.val (Subtype.coe_ne_coe.mpr hne) _ _
          (hI_p p₁) (hI_p p₂)
      · rw [Nat.card_pi]
        have hcard_p : ∀ p : ps, Nat.card (I p).toSubgroup =
            p.val ^ (Nat.card A).factorization p.val := fun p ↦ by
          have : Fact p.val.Prime := ⟨hp_prime p⟩
          have hhall : (I p).toSubgroup.IsHallPiSubgroup {p.val} :=
            (Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {p.val} _).mp
              (isHallPiIdeal_centrallyNilpotentHallIdeal {p.val} A)
          obtain ⟨P, hP⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hhall
          rw [← hP, P.card_eq_multiplicity]
        simp_rw [hcard_p, Finset.univ_eq_attach]
        rw [Finset.prod_attach ps fun p ↦ p ^ (Nat.card A).factorization p]
        exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
    let eqv : (∀ p : ps, I p) ≃ (∀ p : ps, (I p).toSubgroup) :=
      { toFun := fun x p ↦ ⟨(x p).val, (x p).property⟩
        invFun := fun y p ↦ ⟨(y p).val, (y p).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact hbij_mul.comp eqv.bijective
  exact SkewLeftBraceEquiv.ofBijective hom hbij

/-- Evaluating `sylowPiEquiv A` on a single-factor element `Pi.mulSingle p x` returns `(x : A)`. -/
@[simp, grind =]
theorem sylowPiEquiv_apply_single (A : Type*) [SkewLeftBrace A] [Finite A] [IsCentrallyNilpotent A]
    [DecidableEq (Nat.card A).primeFactors]
    (p : (Nat.card A).primeFactors) (x : sylowIdeal p.val A) :
    sylowPiEquiv A
        (Pi.mulSingle (M := fun q : (Nat.card A).primeFactors ↦ sylowIdeal q.val A) p x) =
      (x : A) := by
  let ps := (Nat.card A).primeFactors
  have hcomm : Pairwise fun p₁ p₂ : ps ↦
      ∀ a b : A, a ∈ (sylowIdeal p₁.val A).toSubgroup → b ∈ (sylowIdeal p₂.val A).toSubgroup →
        Commute a b := fun p₁ p₂ hne ↦ by
    have : Fact p₁.val.Prime := ⟨Nat.prime_of_mem_primeFactors p₁.property⟩
    have : Fact p₂.val.Prime := ⟨Nat.prime_of_mem_primeFactors p₂.property⟩
    have h1 : IsPGroup p₁.val (sylowIdeal p₁.val A).toSubgroup :=
      isPiGroup_singleton_iff_isPGroup.mp
        (((Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {p₁.val} _).mp
          (isHallPiIdeal_centrallyNilpotentHallIdeal {p₁.val} A)).1)
    have h2 : IsPGroup p₂.val (sylowIdeal p₂.val A).toSubgroup :=
      isPiGroup_singleton_iff_isPGroup.mp
        (((Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {p₂.val} _).mp
          (isHallPiIdeal_centrallyNilpotentHallIdeal {p₂.val} A)).1)
    exact Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance
      (IsPGroup.disjoint_of_ne p₁.val p₂.val (Subtype.coe_ne_coe.mpr hne) _ _ h1 h2)
  change Subgroup.noncommPiCoprod hcomm
    (fun q : ps ↦ ⟨(Pi.mulSingle (M := fun q : ps ↦ sylowIdeal q.val A) p x q).val,
      (Pi.mulSingle (M := fun q : ps ↦ sylowIdeal q.val A) p x q).property⟩) = (x : A)
  have harg : (fun q : ps ↦
      (⟨(Pi.mulSingle (M := fun q : ps ↦ sylowIdeal q.val A) p x q).val,
        (Pi.mulSingle (M := fun q : ps ↦ sylowIdeal q.val A) p x q).property⟩ :
        (sylowIdeal q.val A).toSubgroup)) =
      Pi.mulSingle (M := fun q : ps ↦ (sylowIdeal q.val A).toSubgroup) p ⟨(x : A), x.property⟩ := by
    ext q
    by_cases hqp : q = p
    · subst hqp
      simp only [Pi.mulSingle_eq_same]
    · simp only [Pi.mulSingle_eq_of_ne hqp]
      rfl
  rw [harg, Subgroup.noncommPiCoprod_mulSingle]

/-- Every finite centrally nilpotent skew left brace is the supremum of its Sylow $p$-ideals. -/
theorem eq_iSup_sylowIdeal (A : Type*) [SkewLeftBrace A] [Finite A] [IsCentrallyNilpotent A] :
    (⨆ p : (Nat.card A).primeFactors, sylowIdeal p.val A) = ⊤ := by
  classical
  let ps := (Nat.card A).primeFactors
  let e := sylowPiEquiv A
  rw [eq_top_iff]
  intro a _
  obtain ⟨x, rfl⟩ := e.surjective a
  have hprod : e.toMulEquiv x =
      e.toMulEquiv (Finset.univ.noncommProd
        (fun p : ps ↦ Pi.mulSingle (M := fun q : ps ↦ sylowIdeal q.val A) p (x p))
        (fun p₁ _ p₂ _ _ ↦ Pi.mulSingle_apply_commute x p₁ p₂)) :=
    congrArg e.toMulEquiv (Finset.noncommProd_mulSingle x).symm
  have hmem : e.toMulEquiv x ∈ (⨆ p : ps, sylowIdeal p.val A).toSubgroup := by
    rw [hprod, Finset.univ.map_noncommProd
      (fun p : ps ↦ Pi.mulSingle (M := fun q : ps ↦ sylowIdeal q.val A) p (x p))
      (fun p₁ _ p₂ _ _ ↦ Pi.mulSingle_apply_commute x p₁ p₂) e.toMulEquiv]
    refine Subgroup.noncommProd_mem _ _ fun p _ ↦ ?_
    change e (Pi.mulSingle (M := fun q : ps ↦ sylowIdeal q.val A) p (x p)) ∈
      ⨆ q : ps, sylowIdeal q.val A
    rw [sylowPiEquiv_apply_single]
    exact le_iSup (fun q : ps ↦ sylowIdeal q.val A) p (x p).property
  exact hmem

end HallSylowDecomposition

/-! ### 5. Nontrivial Separation Witnesses -/

section Witnesses

/-- **Separation witness (lateral nilpotency vs. socle / central nilpotency)**: the trivial skew
left brace on $S_3$ (`TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))`) is nontrivial, left
nilpotent, and right nilpotent, yet neither socle nilpotent nor centrally nilpotent. -/
theorem exists_nontrivial_leftRightNilpotent_not_socleNilpotent :
    ∃ (A : Type) (_ : SkewLeftBrace A),
      Nontrivial A ∧ IsLeftNilpotent A ∧ IsRightNilpotent A ∧
        ¬ IsSocleNilpotent A ∧ ¬ IsCentrallyNilpotent A := by
  let S3 := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
  have htriv : IsTrivial S3 := TrivialSkewLeftBrace.isTrivial
  have hnot_soc : ¬ IsSocleNilpotent S3 := by
    intro hsoc
    have : Group.IsNilpotent (Multiplicative S3) :=
      (isSocleNilpotent_iff_isRightNilpotent_and_isNilpotent (A := S3)).mp hsoc |>.2
    let e : Multiplicative S3 ≃* Equiv.Perm (Fin 3) :=
      { toFun := fun x ↦ Additive.toMul x.toAdd.toAdd
        invFun := fun σ ↦ Multiplicative.ofAdd (TrivialSkewLeftBrace.ofAdd (Additive.ofMul σ))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have : Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
      Group.nilpotent_of_surjective e.toMonoidHom e.surjective
    exact Group.not_isPiNilpotent_three_perm_fin_three.2.2 (IsNilpotent.isPiNilpotent {3})
  have hnot_cent : ¬ IsCentrallyNilpotent S3 := fun hc ↦ hnot_soc hc.toIsSocleNilpotent
  exact ⟨S3, inferInstance, inferInstance, htriv.isLeftNilpotent, htriv.isRightNilpotent,
    hnot_soc, hnot_cent⟩

/-- Carrier of the $6$-element semidirect left brace
$\mathbb{Z}/3\mathbb{Z} \rtimes \mathbb{Z}/2\mathbb{Z}$ with
$(a_1, a_2) + (b_1, b_2) = (a_1 + b_1, a_2 + b_2)$ and
$(a_1, a_2) \cdot (b_1, b_2) = (a_1 + (-1)^{a_2} b_1, a_2 + b_2)$. -/
private structure SemidirectZ3Z2 where
  val : ZMod 3 × ZMod 2
  deriving DecidableEq

private def semidirectZ3Z2Equiv : SemidirectZ3Z2 ≃ ZMod 3 × ZMod 2 where
  toFun := SemidirectZ3Z2.val
  invFun := SemidirectZ3Z2.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private instance : Fintype SemidirectZ3Z2 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 2) semidirectZ3Z2Equiv.symm

private instance : AddCommGroup SemidirectZ3Z2 where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := congrArg SemidirectZ3Z2.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg SemidirectZ3Z2.mk (zero_add x.val)
  add_zero x := congrArg SemidirectZ3Z2.mk (add_zero x.val)
  neg_add_cancel x := congrArg SemidirectZ3Z2.mk (neg_add_cancel x.val)
  add_comm x y := congrArg SemidirectZ3Z2.mk (add_comm x.val y.val)

private instance : SkewLeftBrace SemidirectZ3Z2 where
  one := ⟨0⟩
  mul x y := ⟨(x.val.1 + (if x.val.2 = 0 then y.val.1 else -y.val.1), x.val.2 + y.val.2)⟩
  inv x := ⟨(if x.val.2 = 0 then -x.val.1 else x.val.1, -x.val.2)⟩
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_add := by decide

private instance : Nontrivial SemidirectZ3Z2 :=
  ⟨⟨(1, 0)⟩, ⟨(0, 0)⟩, by decide⟩

/-- **Separation witness (socle + right nilpotency vs. left + central nilpotency)**: the
$6$-element semidirect skew left brace $\mathbb{Z}/3\mathbb{Z} \rtimes \mathbb{Z}/2\mathbb{Z}$ is
nontrivial, right nilpotent, and socle nilpotent, yet neither left nilpotent nor centrally
nilpotent. -/
theorem exists_nontrivial_socleNilpotent_not_leftNilpotent :
    ∃ (A : Type) (_ : SkewLeftBrace A),
      Nontrivial A ∧ IsRightNilpotent A ∧ IsSocleNilpotent A ∧
        ¬ IsLeftNilpotent A ∧ ¬ IsCentrallyNilpotent A := by
  have hstar_snd : ∀ x y : SemidirectZ3Z2, (star x y).val.2 = 0 := by decide
  have hstar_zero_snd : ∀ x y : SemidirectZ3Z2, x.val.2 = 0 → star x y = 0 := by decide
  have hright : IsRightNilpotent SemidirectZ3Z2 := by
    refine isRightNilpotent_iff_rightSeries.mpr ⟨2, eq_bot_iff.mpr ?_⟩
    rw [rightSeries_succ, starSubgroup_le_iff]
    intro x hx y _
    have hsub : starSubgroup (rightSeries (Set.univ : Set SemidirectZ3Z2) Set.univ 0) Set.univ ≤
        { carrier := {w : SemidirectZ3Z2 | w.val.2 = 0}
          zero_mem' := rfl
          add_mem' := fun {u v} hu hv ↦ by
            change u.val.2 + v.val.2 = 0; rw [hu, hv, add_zero]
          neg_mem' := fun {u} hu ↦ by change -u.val.2 = 0; rw [hu, neg_zero] } :=
      starSubgroup_le_iff.mpr fun a _ b _ ↦ hstar_snd a b
    exact AddSubgroup.mem_bot.mpr (hstar_zero_snd x y (hsub hx))
  have hnil_add : Group.IsNilpotent (Multiplicative SemidirectZ3Z2) :=
    (Group.isNilpotent_iff (Multiplicative SemidirectZ3Z2)).mpr
      ⟨1, eq_top_iff.mpr fun x _ ↦ Subgroup.mem_upperCentralSeries_succ_iff.mpr fun y ↦ by
        rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot,
          commutatorElement_eq_one_iff_mul_comm]
        exact congrArg Multiplicative.ofAdd (add_comm x.toAdd y.toAdd)⟩
  have hsoc : IsSocleNilpotent SemidirectZ3Z2 :=
    isSocleNilpotent_iff_isRightNilpotent_and_isNilpotent.mpr ⟨hright, hnil_add⟩
  have hnot_left : ¬ IsLeftNilpotent SemidirectZ3Z2 := by
    intro hleft
    obtain ⟨n, hn⟩ := isLeftNilpotent_iff_leftSeries.mp hleft
    have hmem : ∀ k : ℕ, (⟨(1, 0)⟩ : SemidirectZ3Z2) ∈
        leftSeries (Set.univ : Set SemidirectZ3Z2) Set.univ k := by
      intro k
      induction k with
      | zero => rw [leftSeries_zero, AddSubgroup.closure_univ]; exact AddSubgroup.mem_top _
      | succ k ih =>
        have hstep : star (⟨(0, 1)⟩ : SemidirectZ3Z2) ⟨(1, 0)⟩ = ⟨(1, 0)⟩ := by decide
        rw [leftSeries_succ, ← hstep]
        exact star_mem_starSubgroup (Set.mem_univ _) ih
    have h0 : (⟨(1, 0)⟩ : SemidirectZ3Z2) = 0 := AddSubgroup.mem_bot.mp (hn ▸ hmem n)
    revert h0; decide
  have hnot_cent : ¬ IsCentrallyNilpotent SemidirectZ3Z2 := fun hc ↦
    hnot_left hc.toIsLeftNilpotent
  exact ⟨SemidirectZ3Z2, inferInstance, inferInstance, hright, hsoc, hnot_left, hnot_cent⟩

end Witnesses

end SkewLeftBrace

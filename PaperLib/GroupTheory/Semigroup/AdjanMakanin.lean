module

public import PaperLib.GroupTheory.OneRelator.Defs
public import PaperLib.GroupTheory.Semigroup.SpecialMonoid
public import Mathlib.GroupTheory.PresentedGroup

import PaperLib.GroupTheory.Semigroup.AdjanMinimalPieces
import PaperLib.GroupTheory.Semigroup.MakaninUnitPresentation
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Infix
import TauCeti.GroupTheory.PresentedGroup

/-!
# Makanin's Presentation Theorem, Adjan's Code Theorem, and Lallement's Algorithm

Unconditional formalization (under standard Lean axioms) of two classical cornerstones for the
group of units of special monoids alongside the computable Lallement overlap algorithm:

1. **Makanin's theorem under standard Lean axioms**
   (`SpecialMonoid.bijective_makaninGroupHom`, `SpecialMonoid.makaninGroupEquiv`; Makanin 1966;
   Zhang 1992): for any special monoid `SpecialMonoid R`, identifying minimal invertible pieces
   that become equal in `SpecialMonoid R` yields a presentation `SpecialMonoid.MakaninGroup R`
   isomorphic to `(SpecialMonoid R)ˣ` (proved via Zhang's shortlex unit Knuth–Bendix completion in
   `PaperLib.GroupTheory.Semigroup.MakaninUnitPresentation`). In particular,
   `(SpecialMonoid {r})ˣ` is always a one-relator group
   (`SpecialMonoid.isOneRelatorGroup_units_of_singleton`).
2. **Adjan's overlap code theorem under standard Lean axioms**
   (`SpecialMonoid.adjan_adjanCode_eq_relatorMinimalPieces`; Adjan 1966, Ch. III, Thm. 7;
   Zhang 1992): for any one-relator special monoid `SpecialMonoid {r}`, Adjan's biprefix code
   `FreeMonoid.adjanCode {r}` coincides with the set of minimal invertible pieces
   `SpecialMonoid.relatorMinimalPieces {r}` (proved via `AdjanMinimalPieces`).
3. **Lallement's overlap algorithm under standard Lean axioms** (`FreeMonoid.lallementCode`,
   `FreeMonoid.lallementCode_eq_adjanCode`; Lallement 1974): finite inflationary saturation over
   the subword universe of `R` computes `FreeMonoid.adjanCode (R : Set (FreeMonoid α))`.
4. **Unconditional base cases and sharpness**: Makanin isomorphism for trivial relator `{1}` and
   overlap-free one-relator base cases, plus multi-relator sharpness of Adjan's algorithm via
   `SpecialMonoid.adjanCounterexampleRels`.

## Main declarations

- `SpecialMonoid.unitPieceSetoid`, `SpecialMonoid.UnitPieceClass`,
  `SpecialMonoid.makaninWordRelator`, `SpecialMonoid.makaninRelators`,
  `SpecialMonoid.MakaninGroup`, `SpecialMonoid.makaninGroupHom`: canonical presentation and
  surjective homomorphism onto `(SpecialMonoid R)ˣ`.
- `SpecialMonoid.bijective_makaninGroupHom`, `SpecialMonoid.makaninGroupEquiv`,
  `SpecialMonoid.makaninGroupEquiv_apply`, `SpecialMonoid.makaninGroupEquiv_of`,
  `SpecialMonoid.makaninGroupEquiv_symm_of`, `SpecialMonoid.isOneRelatorGroup_units_of_singleton`:
  Makanin's theorem (1966) and its isomorphism and one-relator corollaries under standard Lean
  axioms.
- `SpecialMonoid.adjanOneRelatorWord`, `SpecialMonoid.adjanOneRelatorWord_def`,
  `SpecialMonoid.AdjanOneRelatorGroup`, `SpecialMonoid.adjanOneRelatorHom`,
  `SpecialMonoid.adjanOneRelatorHom_of`, `SpecialMonoid.bijective_adjanOneRelatorHom`,
  `SpecialMonoid.adjanOneRelatorEquiv`, `SpecialMonoid.adjanOneRelatorEquiv_apply`,
  `SpecialMonoid.adjanOneRelatorEquiv_of`, `SpecialMonoid.adjanOneRelatorEquiv_symm_of`:
  Adjan's unquotiented one-relator unit presentation on `relatorMinimalPieces {r}` and its
  canonical isomorphism onto `(SpecialMonoid {r})ˣ`.
- `SpecialMonoid.adjan_adjanCode_eq_relatorMinimalPieces`,
  `SpecialMonoid.adjanClosure_singleton_eq_closure_relatorMinimalPieces`,
  `SpecialMonoid.mem_adjanCode_singleton_iff`: Adjan's theorem (1966) and corollaries.
- `FreeMonoid.wordSubwords`, `FreeMonoid.lallementCanAdd`, `FreeMonoid.lallementStep`,
  `FreeMonoid.lallementSat`, `FreeMonoid.lallementCode`, `FreeMonoid.lallementCode_eq_adjanCode`:
  computable Lallement algorithm and soundness/completeness proof under standard Lean axioms.
- `SpecialMonoid.makaninGroupHom_singleton_one_bijective`,
  `SpecialMonoid.lallementCode_singleton_of_isOverlapFree`,
  `SpecialMonoid.adjan_fails_multiRelator`: unconditional base cases and sharpness witness under
  standard Lean axioms.

## Source correspondence

* G. S. Makanin (1966), *On the identity problem for finitely defined semigroups*,
  Dokl. Akad. Nauk SSSR 171, 285–287; L. Zhang (1992), *Applying rewriting methods to special
  monoids*, Math. Proc. Cambridge Philos. Soc. 112, 495–505.
* S. I. Adjan (1966), *Defining relations and algorithmic problems for groups and semigroups*,
  Trudy Mat. Inst. Steklov. 85, Chapter III, Theorem 7; L. Zhang (1992), *Proc. Amer. Math. Soc.*
  116, 1–3; G. Lallement (1974), *On monoids presented by a single relation*, J. Algebra 32,
  370–388, Theorem 1(i).

## Formalization notes

None.

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace SpecialMonoid

section MakaninPresentation

/-- Setoid on `relatorMinimalPieces R` identifying pieces whose images in `SpecialMonoid R`
coincide. -/
@[expose] def unitPieceSetoid {α : Type u} (R : Set (FreeMonoid α)) :
    Setoid (relatorMinimalPieces R) where
  r u v := mk R u.val = mk R v.val
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- Quotient alphabet $B = \{ \overline{r}_{ij} \}$ of minimal invertible pieces modulo equality
in `SpecialMonoid R`. -/
abbrev UnitPieceClass {α : Type u} (R : Set (FreeMonoid α)) : Type u :=
  Quotient (unitPieceSetoid R)

private lemma isUnit_of_mem_relatorMinimalPieces {α : Type u} {R : Set (FreeMonoid α)}
    {u : FreeMonoid α} (hu : u ∈ relatorMinimalPieces R) : IsUnit (mk R u) := by
  rcases hu with ⟨_, hr, hu'⟩
  exact (FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces _ hu').2.1

/-- Makanin group relator $\overline{r}_1 \cdots \overline{r}_k \in F(B)$ obtained by factoring
`r ∈ R` into its unique sequence of minimal invertible pieces and mapping each piece to its
equivalence class in `UnitPieceClass R`. -/
@[expose] noncomputable def makaninWordRelator {α : Type u} (R : Set (FreeMonoid α))
    (r : FreeMonoid α) (hr : r ∈ R) : FreeGroup (UnitPieceClass R) :=
  let hw : IsUnit (mk R r) := by rw [mk_eq_one_of_mem hr]; exact isUnit_one
  let L := FreeMonoid.minInvertiblePieces (mk R) r hw
  (L.attach.map fun u ↦ FreeGroup.of ⟦⟨u.val, ⟨r, hr, u.property⟩⟩⟧).prod

/-- Defining relator set of Makanin's group presentation `MakaninGroup R`. -/
@[expose] noncomputable def makaninRelators {α : Type u} (R : Set (FreeMonoid α)) :
    Set (FreeGroup (UnitPieceClass R)) :=
  {w : FreeGroup (UnitPieceClass R) | ∃ r : FreeMonoid α, ∃ hr : r ∈ R,
    w = makaninWordRelator R r hr}

/-- Makanin's presented group $\mathrm{Gp}\langle B \mid \overline{r}_{i1}\cdots
\overline{r}_{ik_i} = 1\ (i \in I)\rangle$ associated with `SpecialMonoid R`. -/
noncomputable abbrev MakaninGroup {α : Type u} (R : Set (FreeMonoid α)) : Type u :=
  PresentedGroup (makaninRelators R)

private noncomputable def unitPieceGenMap {α : Type u} (R : Set (FreeMonoid α)) :
    UnitPieceClass R → (SpecialMonoid R)ˣ :=
  Quotient.lift (fun u ↦ (isUnit_of_mem_relatorMinimalPieces u.property).unit)
    fun _ _ huv ↦ Units.ext huv

private lemma coe_lift_unitPieceGenMap {α : Type u} (R : Set (FreeMonoid α)) (r : FreeMonoid α)
    (hr : r ∈ R) :
    ((FreeGroup.lift (unitPieceGenMap R) (makaninWordRelator R r hr) : (SpecialMonoid R)ˣ) :
      SpecialMonoid R) = mk R r := by
  have hprod : ∀ Ls : List (relatorMinimalPieces R),
      ((FreeGroup.lift (unitPieceGenMap R) (Ls.map fun u ↦ FreeGroup.of ⟦u⟧).prod :
          (SpecialMonoid R)ˣ) : SpecialMonoid R) = mk R (Ls.map Subtype.val).prod := by
    intro Ls
    induction Ls with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, FreeGroup.lift_apply_of, ih]
      dsimp only [unitPieceGenMap]
      rw [Quotient.lift_mk, IsUnit.unit_spec, List.map_cons, List.prod_cons, map_mul]
  let hw : IsUnit (mk R r) := by rw [mk_eq_one_of_mem hr]; exact isUnit_one
  let L := FreeMonoid.minInvertiblePieces (mk R) r hw
  let Ls : List (relatorMinimalPieces R) := L.attach.map fun u ↦ ⟨u.val, ⟨r, hr, u.property⟩⟩
  have hmap1 : makaninWordRelator R r hr = (Ls.map fun u ↦ FreeGroup.of ⟦u⟧).prod := by
    simp only [makaninWordRelator, Ls, List.map_map]
    rfl
  have hmap2 : Ls.map Subtype.val = L := by
    dsimp only [Ls]
    rw [List.map_map]
    simpa only [id_eq, Function.comp_def, List.map_id] using List.attach_map_val (l := L) (f := id)
  rw [hmap1, hprod Ls, hmap2, FreeMonoid.minInvertiblePieces_prod]

/-- Canonical group homomorphism `MakaninGroup R →* (SpecialMonoid R)ˣ` sending each piece class
`⟦u⟧` to the unit `mk R u` in `SpecialMonoid R`. -/
noncomputable def makaninGroupHom {α : Type u} (R : Set (FreeMonoid α)) :
    MakaninGroup R →* (SpecialMonoid R)ˣ :=
  PresentedGroup.toGroup (f := unitPieceGenMap R) fun w hw ↦ by
    rcases hw with ⟨r, hr, rfl⟩
    apply Units.ext
    rw [coe_lift_unitPieceGenMap R r hr, mk_eq_one_of_mem hr, Units.val_one]

@[simp] theorem makaninGroupHom_of {α : Type u} (R : Set (FreeMonoid α))
    (u : relatorMinimalPieces R) :
    ((makaninGroupHom R (PresentedGroup.of ⟦u⟧) : (SpecialMonoid R)ˣ) : SpecialMonoid R) =
      mk R u.val := by
  dsimp only [makaninGroupHom]
  rw [PresentedGroup.toGroup.of]
  rfl

/-- Unconditional surjectivity of `makaninGroupHom R` (under standard Lean axioms): every unit of
`SpecialMonoid R` lies in the image of `makaninGroupHom R`. -/
theorem surjective_makaninGroupHom {α : Type u} (R : Set (FreeMonoid α)) :
    Function.Surjective (makaninGroupHom R) := by
  intro x
  have hx_mem : (x : SpecialMonoid R) ∈ IsUnit.submonoid (SpecialMonoid R) :=
    (IsUnit.mem_submonoid_iff _).mpr x.isUnit
  rw [units_eq_closure_minimal_pieces R] at hx_mem
  have hclosure : ∀ y ∈ Submonoid.closure (mk R '' relatorMinimalPieces R),
      ∃ g : MakaninGroup R, ((makaninGroupHom R g : (SpecialMonoid R)ˣ) : SpecialMonoid R) = y := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem z hz =>
      rcases hz with ⟨u, hu, rfl⟩
      exact ⟨PresentedGroup.of ⟦⟨u, hu⟩⟧, makaninGroupHom_of R ⟨u, hu⟩⟩
    | one => exact ⟨1, by rw [map_one, Units.val_one]⟩
    | mul a b _ _ iha ihb =>
      rcases iha with ⟨ga, hga⟩
      rcases ihb with ⟨gb, hgb⟩
      exact ⟨ga * gb, by rw [map_mul, Units.val_mul, hga, hgb]⟩
  obtain ⟨g, hg⟩ := hclosure (x : SpecialMonoid R) hx_mem
  exact ⟨g, Units.ext hg⟩

end MakaninPresentation

section TheoremsAndCorollaries

/-- **Makanin's Theorem** (proved unconditionally under standard Lean axioms; Makanin 1966,
*Dokl. Akad. Nauk SSSR* 171, 285–287; Zhang 1992, *Math. Proc. Cambridge Philos. Soc.* 112,
495–505, Theorem 3.4): for every special monoid `SpecialMonoid R` (`α : Type u`,
`R : Set (FreeMonoid α)`), the canonical homomorphism
`makaninGroupHom R : MakaninGroup R →* (SpecialMonoid R)ˣ` is bijective. -/
theorem bijective_makaninGroupHom {α : Type u} (R : Set (FreeMonoid α)) :
    Function.Bijective (makaninGroupHom R) := by
  refine ⟨?_, surjective_makaninGroupHom R⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  let p_of : relatorMinimalPieces R → MakaninGroup R := fun u ↦ PresentedGroup.of ⟦u⟧
  have hrel_eq : ∀ (r : FreeMonoid α) (hr : r ∈ R),
      ((FreeMonoid.minInvertiblePieces (mk R) r
        (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)).attach.map
        fun u ↦ p_of ⟨u.val, ⟨r, hr, u.property⟩⟩).prod = 1 := by
    intro r hr
    have hmk : PresentedGroup.mk (makaninRelators R) (makaninWordRelator R r hr) = 1 :=
      (QuotientGroup.eq_one_iff (N := Subgroup.normalClosure (makaninRelators R)) _).mpr
        (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)
    rw [makaninWordRelator, map_list_prod] at hmk
    simpa only [List.map_map, Function.comp_def, p_of, PresentedGroup.of] using hmk
  have hinv_rep : ∀ u : relatorMinimalPieces R,
      ∃ L : List (relatorMinimalPieces R), (p_of u)⁻¹ = (L.map p_of).prod := by
    intro u
    rcases u.property with ⟨r, hr, hu⟩
    let hw : IsUnit (mk R r) := by rw [mk_eq_one_of_mem hr]; exact isUnit_one
    let L := FreeMonoid.minInvertiblePieces (mk R) r hw
    let Ls : List (relatorMinimalPieces R) := L.attach.map fun v ↦ ⟨v.val, ⟨r, hr, v.property⟩⟩
    have hu_mem : u ∈ Ls := by
      rw [List.mem_map]
      exact ⟨⟨u.val, hu⟩, List.mem_attach L ⟨u.val, hu⟩, Subtype.ext rfl⟩
    obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hu_mem
    have hprod1 : (Ls.map p_of).prod = 1 := by
      simpa only [Ls, List.map_map, Function.comp_def] using hrel_eq r hr
    rw [hsplit, List.map_append, List.prod_append, List.map_cons, List.prod_cons] at hprod1
    refine ⟨L₂ ++ L₁, ?_⟩
    rw [List.map_append, List.prod_append]
    refine inv_eq_of_mul_eq_one_right ?_
    calc (p_of u) * ((L₂.map p_of).prod * (L₁.map p_of).prod)
        = (L₁.map p_of).prod⁻¹ *
            ((L₁.map p_of).prod * (p_of u * (L₂.map p_of).prod) * (L₁.map p_of).prod) := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = 1 := by rw [hprod1, one_mul, inv_mul_cancel]
  have hpos : ∀ w : FreeGroup (UnitPieceClass R),
      ∃ L : List (relatorMinimalPieces R),
        PresentedGroup.mk (makaninRelators R) w = (L.map p_of).prod := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => exact ⟨[], rfl⟩
    | of q =>
      refine Quotient.inductionOn q fun u ↦ ⟨[u], by simp [p_of, PresentedGroup.of]⟩
    | inv_of q =>
      refine Quotient.inductionOn q fun u ↦ ?_
      simpa only [map_inv, p_of, PresentedGroup.of] using hinv_rep u
    | mul a b iha ihb =>
      rcases iha with ⟨La, ha⟩
      rcases ihb with ⟨Lb, hb⟩
      exact ⟨La ++ Lb, by rw [map_mul, ha, hb, List.map_append, List.prod_append]⟩
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (makaninRelators R) g
  obtain ⟨L, hg_rep⟩ := hpos w
  have hhom_prod : ∀ K : List (relatorMinimalPieces R),
      ((makaninGroupHom R (K.map p_of).prod : (SpecialMonoid R)ˣ) : SpecialMonoid R) =
        mk R (K.map Subtype.val).prod := by
    intro K
    induction K with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, makaninGroupHom_of, ih,
        List.map_cons, List.prod_cons, map_mul]
  have hmk1 : mk R (L.map Subtype.val).prod = 1 := by
    rw [← hhom_prod L, ← hg_rep, hg, Units.val_one]
  rw [hg_rep]
  exact PaperLib.GroupTheory.Semigroup.eq_one_of_mk_prod_eq_one R p_of
    (fun _ _ huv ↦ congrArg PresentedGroup.of (Quotient.sound huv)) hrel_eq L hmk1

/-- Canonical group isomorphism `MakaninGroup R ≃* (SpecialMonoid R)ˣ` for any relator set
`R : Set (FreeMonoid α)` under standard Lean axioms. -/
noncomputable def makaninGroupEquiv {α : Type u} (R : Set (FreeMonoid α)) :
    MakaninGroup R ≃* (SpecialMonoid R)ˣ :=
  MulEquiv.ofBijective (makaninGroupHom R) (bijective_makaninGroupHom R)

/-- Evaluation of `makaninGroupEquiv R` as `makaninGroupHom R`. -/
@[simp] theorem makaninGroupEquiv_apply {α : Type u} (R : Set (FreeMonoid α))
    (g : MakaninGroup R) :
    makaninGroupEquiv R g = makaninGroupHom R g := by
  unfold makaninGroupEquiv; rfl

/-- Evaluation of `makaninGroupEquiv R` on a generator class `⟦u⟧`. -/
theorem makaninGroupEquiv_of {α : Type u} (R : Set (FreeMonoid α))
    (u : relatorMinimalPieces R) :
    ((makaninGroupEquiv R (PresentedGroup.of ⟦u⟧) : (SpecialMonoid R)ˣ) : SpecialMonoid R) =
      mk R u.val := by
  rw [makaninGroupEquiv_apply, makaninGroupHom_of]

/-- Inverse evaluation of `(makaninGroupEquiv R).symm` on a unit representing `mk R u.1`. -/
theorem makaninGroupEquiv_symm_of {α : Type u} (R : Set (FreeMonoid α))
    (u : relatorMinimalPieces R) {x : (SpecialMonoid R)ˣ}
    (hx : (x : SpecialMonoid R) = mk R u.val) :
    (makaninGroupEquiv R).symm x = PresentedGroup.of ⟦u⟧ := by
  rw [(makaninGroupEquiv R).symm_apply_eq]
  apply Units.ext
  rw [hx, makaninGroupEquiv_apply, makaninGroupHom_of]

/-- **Adjan's One-Relator Unit Group Theorem**: the group of units `(SpecialMonoid {r})ˣ` of any
one-relator special monoid is a one-relator group (`Group.IsOneRelatorGroup`, under standard Lean
axioms). -/
theorem isOneRelatorGroup_units_of_singleton {α : Type u} (r : FreeMonoid α) :
    Group.IsOneRelatorGroup (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ := by
  let r₀ : FreeGroup (UnitPieceClass ({r} : Set (FreeMonoid α))) :=
    makaninWordRelator ({r} : Set (FreeMonoid α)) r (Set.mem_singleton r)
  have hrel : makaninRelators ({r} : Set (FreeMonoid α)) = {r₀} := by
    ext w
    simp only [makaninRelators, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      subst hq; rfl
    · rintro rfl
      exact ⟨r, Set.mem_singleton r, rfl⟩
  let e1 : (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ ≃*
      MakaninGroup ({r} : Set (FreeMonoid α)) :=
    (makaninGroupEquiv ({r} : Set (FreeMonoid α))).symm
  let e2 : MakaninGroup ({r} : Set (FreeMonoid α)) ≃*
      PresentedGroup ({r₀} : Set (FreeGroup (UnitPieceClass ({r} : Set (FreeMonoid α))))) :=
    PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hrel)
  exact ⟨⟨UnitPieceClass ({r} : Set (FreeMonoid α)), r₀, ⟨e1.trans e2⟩⟩⟩

private lemma freeGroup_lift_prod_map_of {β : Type u} {G : Type*} [Group G]
    (f : β → G) (L : List β) :
    FreeGroup.lift f (L.map FreeGroup.of).prod = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, map_mul, FreeGroup.lift_apply_of, ih,
      List.map_cons, List.prod_cons]

/-- Unquotiented one-relator word `r₁ ⋯ rₖ ∈ F(relatorMinimalPieces {r})` obtained from the
unique minimal invertible piece decomposition of `r`. -/
@[expose] noncomputable def adjanOneRelatorWord {α : Type u} (r : FreeMonoid α) :
    FreeGroup (relatorMinimalPieces ({r} : Set (FreeMonoid α))) :=
  let hw : IsUnit (mk ({r} : Set (FreeMonoid α)) r) := by
    rw [mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one
  let L := FreeMonoid.minInvertiblePieces (mk ({r} : Set (FreeMonoid α))) r hw
  (L.attach.map fun u ↦ FreeGroup.of ⟨u.val, ⟨r, Set.mem_singleton r, u.property⟩⟩).prod

/-- Definitional unfolding of `SpecialMonoid.adjanOneRelatorWord`. -/
theorem adjanOneRelatorWord_def {α : Type u} (r : FreeMonoid α) :
    adjanOneRelatorWord r =
      ((FreeMonoid.minInvertiblePieces (mk ({r} : Set (FreeMonoid α))) r
          (by rw [mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one)).attach.map
        fun u ↦ FreeGroup.of ⟨u.val, ⟨r, Set.mem_singleton r, u.property⟩⟩).prod :=
  rfl

/-- Unquotiented one-relator group presentation on `relatorMinimalPieces {r}` associated with a
one-relator special monoid `SpecialMonoid {r}`. -/
noncomputable abbrev AdjanOneRelatorGroup {α : Type u} (r : FreeMonoid α) : Type u :=
  PresentedGroup ({adjanOneRelatorWord r} :
    Set (FreeGroup (relatorMinimalPieces ({r} : Set (FreeMonoid α)))))

private noncomputable def adjanOneRelatorGenMap {α : Type u} (r : FreeMonoid α) :
    relatorMinimalPieces ({r} : Set (FreeMonoid α)) →
      (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ :=
  fun u ↦ (isUnit_of_mem_relatorMinimalPieces u.property).unit

/-- Canonical homomorphism `AdjanOneRelatorGroup r →* (SpecialMonoid {r})ˣ` mapping each
minimal invertible piece `u ∈ relatorMinimalPieces {r}` to `mk {r} u.1`. -/
noncomputable def adjanOneRelatorHom {α : Type u} (r : FreeMonoid α) :
    AdjanOneRelatorGroup r →* (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ :=
  PresentedGroup.toGroup (f := adjanOneRelatorGenMap r) fun w hw ↦ by
    rcases hw with rfl
    apply Units.ext
    let R₁ : Set (FreeMonoid α) := {r}
    let hw' : IsUnit (mk R₁ r) := by rw [mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one
    let L := FreeMonoid.minInvertiblePieces (mk R₁) r hw'
    let Ls : List (relatorMinimalPieces R₁) :=
      L.attach.map fun u ↦ ⟨u.val, ⟨r, Set.mem_singleton r, u.property⟩⟩
    have hword : adjanOneRelatorWord r = (Ls.map FreeGroup.of).prod := by
      simp only [adjanOneRelatorWord, Ls, List.map_map]; rfl
    have hprod : ∀ K : List (relatorMinimalPieces R₁),
        ((K.map (adjanOneRelatorGenMap r)).prod : SpecialMonoid R₁) =
          mk R₁ (K.map Subtype.val).prod := by
      intro K; induction K with
      | nil => simp
      | cons u us ih =>
        rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, List.prod_cons,
          map_mul]
        rfl
    have hmap2 : Ls.map Subtype.val = L := by
      dsimp only [Ls]; rw [List.map_map]
      simpa only [id_eq, Function.comp_def, List.map_id] using
        List.attach_map_val (l := L) (f := id)
    rw [hword, freeGroup_lift_prod_map_of, hprod Ls, hmap2, FreeMonoid.minInvertiblePieces_prod,
      mk_eq_one_of_mem (Set.mem_singleton r), Units.val_one]

@[simp] theorem adjanOneRelatorHom_of {α : Type u} (r : FreeMonoid α)
    (u : relatorMinimalPieces ({r} : Set (FreeMonoid α))) :
    ((adjanOneRelatorHom r (PresentedGroup.of u) :
        (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ) :
      SpecialMonoid ({r} : Set (FreeMonoid α))) =
      mk ({r} : Set (FreeMonoid α)) u.val := by
  dsimp only [adjanOneRelatorHom]
  rw [PresentedGroup.toGroup.of]
  rfl

private lemma presentedGroup_hom_ext {β : Type u} {S : Set (FreeGroup β)}
    {G : Type*} [Group G] {φ ψ : PresentedGroup S →* G}
    (h : ∀ b : β, φ (PresentedGroup.of b) = ψ (PresentedGroup.of b)) : φ = ψ := by
  apply MonoidHom.ext; intro x
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective S x
  induction w using FreeGroup.induction_on with
  | one => simp
  | of b => exact h b
  | inv_of b => simp only [map_inv]; exact congrArg Inv.inv (h b)
  | mul a b iha ihb => simp only [map_mul]; rw [iha, ihb]

/-- Unconditional bijectivity of `adjanOneRelatorHom r` (Adjan 1966; proved under standard Lean
axioms): the unquotiented one-relator presentation `AdjanOneRelatorGroup r` on
`relatorMinimalPieces {r}` is canonically isomorphic to `(SpecialMonoid {r})ˣ`. -/
theorem bijective_adjanOneRelatorHom {α : Type u} (r : FreeMonoid α) :
    Function.Bijective (adjanOneRelatorHom r) := by
  let R₁ : Set (FreeMonoid α) := {r}
  let hw : IsUnit (mk R₁ r) := by rw [mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one
  let L := FreeMonoid.minInvertiblePieces (mk R₁) r hw
  let Ls : List (relatorMinimalPieces R₁) :=
    L.attach.map fun u ↦ ⟨u.val, ⟨r, Set.mem_singleton r, u.property⟩⟩
  have hword : adjanOneRelatorWord r = (Ls.map FreeGroup.of).prod := by
    simp only [adjanOneRelatorWord, Ls, List.map_map]; rfl
  have hmakanin : makaninWordRelator R₁ r (Set.mem_singleton r) =
      (Ls.map fun u ↦ FreeGroup.of ⟦u⟧).prod := by
    simp only [makaninWordRelator, Ls, List.map_map]; rfl
  let toMak : AdjanOneRelatorGroup r →* MakaninGroup R₁ :=
    PresentedGroup.toGroup (f := fun u ↦ PresentedGroup.of ⟦u⟧) fun w hw' ↦ by
      rcases hw' with rfl
      rw [hword, freeGroup_lift_prod_map_of]
      have hmk : PresentedGroup.mk (makaninRelators R₁)
          (makaninWordRelator R₁ r (Set.mem_singleton r)) = 1 :=
        PresentedGroup.one_of_mem ⟨r, Set.mem_singleton r, rfl⟩
      rw [hmakanin, map_list_prod] at hmk
      simpa only [List.map_map, Function.comp_def, PresentedGroup.of] using hmk
  let qInv : UnitPieceClass R₁ → AdjanOneRelatorGroup r :=
    Quotient.lift (fun u ↦ PresentedGroup.of u) fun u v huv ↦
      congrArg PresentedGroup.of
        (Subtype.ext
          (PaperLib.GroupTheory.Semigroup.injOn_mk_relatorMinimalPieces_singleton r u.property
              v.property huv))
  let fromMak : MakaninGroup R₁ →* AdjanOneRelatorGroup r :=
    PresentedGroup.toGroup (f := qInv) fun w hw' ↦ by
      rcases hw' with ⟨q, hq', rfl⟩
      have hq_eq : q = r := Set.mem_singleton_iff.mp hq'
      have hmw : makaninWordRelator R₁ q hq' = (Ls.map fun u ↦ FreeGroup.of ⟦u⟧).prod := by
        revert hq'; rw [hq_eq]; intro _; exact hmakanin
      have hmap : ∀ K : List (relatorMinimalPieces R₁),
          FreeGroup.lift qInv (K.map fun u ↦ FreeGroup.of ⟦u⟧).prod =
            (K.map fun u ↦ PresentedGroup.of (rels := {adjanOneRelatorWord r}) u).prod := by
        intro K; induction K with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.prod_cons, map_mul, FreeGroup.lift_apply_of, ih,
            List.map_cons, List.prod_cons]; rfl
      have hmk :
          (Ls.map fun u ↦ PresentedGroup.of (rels := {adjanOneRelatorWord r}) u).prod = 1 := by
        have hlist : ∀ K : List (relatorMinimalPieces R₁),
            (K.map fun u ↦ PresentedGroup.of (rels := {adjanOneRelatorWord r}) u).prod =
              PresentedGroup.mk ({adjanOneRelatorWord r} : Set _) (K.map FreeGroup.of).prod := by
          intro K; induction K with
          | nil => simp
          | cons x xs ih =>
            rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul]; rfl
        rw [hlist Ls, ← hword]
        exact PresentedGroup.one_of_mem (Set.mem_singleton _)
      rw [hmw, hmap Ls, hmk]
  have hL : fromMak.comp toMak = MonoidHom.id _ := presentedGroup_hom_ext fun u ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    have h1 : toMak (PresentedGroup.of u) = PresentedGroup.of ⟦u⟧ := by
      dsimp only [toMak]; rw [PresentedGroup.toGroup.of]
    have h2 : fromMak (PresentedGroup.of ⟦u⟧) = PresentedGroup.of u := by
      dsimp only [fromMak]; rw [PresentedGroup.toGroup.of]; rfl
    rw [h1, h2]
  have hR : toMak.comp fromMak = MonoidHom.id _ := presentedGroup_hom_ext fun q ↦
    Quotient.inductionOn q fun u ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have h1 : fromMak (PresentedGroup.of ⟦u⟧) = PresentedGroup.of u := by
        dsimp only [fromMak]; rw [PresentedGroup.toGroup.of]; rfl
      have h2 : toMak (PresentedGroup.of u) = PresentedGroup.of ⟦u⟧ := by
        dsimp only [toMak]; rw [PresentedGroup.toGroup.of]
      rw [h1, h2]
  have hbij_toMak : Function.Bijective toMak :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fromMak, DFunLike.congr_fun hL, DFunLike.congr_fun hR⟩
  have hcomp : (makaninGroupHom R₁).comp toMak = adjanOneRelatorHom r :=
    presentedGroup_hom_ext fun u ↦ Units.ext <| by
      have hto : toMak (PresentedGroup.of u) = PresentedGroup.of ⟦u⟧ := by
        dsimp only [toMak]; rw [PresentedGroup.toGroup.of]
      rw [MonoidHom.comp_apply, hto, makaninGroupHom_of, adjanOneRelatorHom_of]
  rw [← hcomp]
  exact (bijective_makaninGroupHom R₁).comp hbij_toMak

/-- Canonical group isomorphism `AdjanOneRelatorGroup r ≃* (SpecialMonoid {r})ˣ` from the
unquotiented one-relator presentation over `relatorMinimalPieces {r}`. -/
noncomputable def adjanOneRelatorEquiv {α : Type u} (r : FreeMonoid α) :
    AdjanOneRelatorGroup r ≃* (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ :=
  MulEquiv.ofBijective (adjanOneRelatorHom r) (bijective_adjanOneRelatorHom r)

/-- Evaluation of `adjanOneRelatorEquiv r` as `adjanOneRelatorHom r`. -/
@[simp] theorem adjanOneRelatorEquiv_apply {α : Type u} (r : FreeMonoid α)
    (g : AdjanOneRelatorGroup r) :
    adjanOneRelatorEquiv r g = adjanOneRelatorHom r g := by
  unfold adjanOneRelatorEquiv; rfl

/-- Evaluation of `adjanOneRelatorEquiv r` on a minimal piece generator `u`. -/
theorem adjanOneRelatorEquiv_of {α : Type u} (r : FreeMonoid α)
    (u : relatorMinimalPieces ({r} : Set (FreeMonoid α))) :
    ((adjanOneRelatorEquiv r (PresentedGroup.of u) :
        (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ) :
      SpecialMonoid ({r} : Set (FreeMonoid α))) =
      mk ({r} : Set (FreeMonoid α)) u.val := by
  rw [adjanOneRelatorEquiv_apply, adjanOneRelatorHom_of]

/-- Inverse evaluation of `(adjanOneRelatorEquiv r).symm` on a unit representing `mk {r} u.1`. -/
theorem adjanOneRelatorEquiv_symm_of {α : Type u} (r : FreeMonoid α)
    (u : relatorMinimalPieces ({r} : Set (FreeMonoid α)))
    {x : (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ}
    (hx : (x : SpecialMonoid ({r} : Set (FreeMonoid α))) =
      mk ({r} : Set (FreeMonoid α)) u.val) :
    (adjanOneRelatorEquiv r).symm x = PresentedGroup.of u := by
  rw [(adjanOneRelatorEquiv r).symm_apply_eq]
  apply Units.ext
  rw [hx, adjanOneRelatorEquiv_apply, adjanOneRelatorHom_of]

/-- **Adjan's Overlap Code Theorem** (proved unconditionally under standard Lean axioms via
`FreeMonoid.adjanCode_singleton_eq_relatorMinimalPieces`; Adjan 1966, *Trudy Mat. Inst. Steklov.*
85, Chapter III, Theorem 7; Zhang 1992, *Proc. Amer. Math. Soc.* 116, 1–3): for every one-relator
special monoid `SpecialMonoid {r}`, Adjan's biprefix code `FreeMonoid.adjanCode {r}` coincides with
the set of minimal invertible pieces `SpecialMonoid.relatorMinimalPieces {r}`. -/
theorem adjan_adjanCode_eq_relatorMinimalPieces {α : Type u} (r : FreeMonoid α) :
    FreeMonoid.adjanCode ({r} : Set (FreeMonoid α)) =
      SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α)) :=
  PaperLib.GroupTheory.Semigroup.adjanCode_singleton_eq_relatorMinimalPieces r

/-- For any single relator `r : FreeMonoid α`, Adjan's closure `adjanClosure {r}` equals the
submonoid generated by `relatorMinimalPieces {r}` (under standard Lean axioms). -/
theorem adjanClosure_singleton_eq_closure_relatorMinimalPieces {α : Type u} (r : FreeMonoid α) :
    FreeMonoid.adjanClosure ({r} : Set (FreeMonoid α)) =
      Submonoid.closure (SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α))) := by
  rw [← FreeMonoid.closure_adjanCode_eq {r}, adjan_adjanCode_eq_relatorMinimalPieces r]

/-- For any single relator `r : FreeMonoid α`, membership of a word in `adjanCode {r}` is
equivalent to membership in `relatorMinimalPieces {r}` (under standard Lean axioms). -/
theorem mem_adjanCode_singleton_iff {α : Type u} (r u : FreeMonoid α) :
    u ∈ FreeMonoid.adjanCode ({r} : Set (FreeMonoid α)) ↔
      u ∈ SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α)) := by
  rw [adjan_adjanCode_eq_relatorMinimalPieces r]

end TheoremsAndCorollaries

end SpecialMonoid

/-! ### 2. Lallement's Computable Overlap Algorithm for `adjanCode` -/

namespace FreeMonoid

section LallementAlgorithm

/-- Local decidable equality on `FreeMonoid α` induced by `toListEquiv` for finite subword
saturation in Lallement's algorithm. -/
local instance instDecidableEqFreeMonoidLallement {α : Type*} [DecidableEq α] :
    DecidableEq (FreeMonoid α) :=
  toListEquiv.decidableEq

private lemma subset_iterate_of_inflationary_sub {β : Type*} {U : Finset β}
    {f : Finset β → Finset β} (hf_sub : ∀ S ⊆ U, S ⊆ f S ∧ f S ⊆ U)
    (S₀ : Finset β) (hS₀ : S₀ ⊆ U) : ∀ k, S₀ ⊆ f^[k] S₀ ∧ f^[k] S₀ ⊆ U
  | 0 => ⟨Finset.Subset.rfl, hS₀⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := subset_iterate_of_inflationary_sub hf_sub S₀ hS₀ k
    obtain ⟨h3, h4⟩ := hf_sub (f^[k] S₀) h2
    exact ⟨h1.trans h3, h4⟩

private lemma iterate_fixed_or_card_ge_sub {β : Type*} {U : Finset β}
    {f : Finset β → Finset β} (hf_sub : ∀ S ⊆ U, S ⊆ f S ∧ f S ⊆ U)
    (S₀ : Finset β) (hS₀ : S₀ ⊆ U) :
    ∀ k, f (f^[k] S₀) = f^[k] S₀ ∨ k ≤ (f^[k] S₀).card
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iterate_fixed_or_card_ge_sub hf_sub S₀ hS₀ k with hfix | hcard
    · exact Or.inl (by rw [hfix, hfix])
    · have hkU : f^[k] S₀ ⊆ U := (subset_iterate_of_inflationary_sub hf_sub S₀ hS₀ k).2
      have hinc := (hf_sub (f^[k] S₀) hkU).1
      by_cases hEq : f (f^[k] S₀) = f^[k] S₀
      · exact Or.inl (by rw [hEq, hEq])
      · right
        have hss : f^[k] S₀ ⊂ f (f^[k] S₀) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hinc, Ne.symm hEq⟩
        have hlt : (f^[k] S₀).card < (f (f^[k] S₀)).card := Finset.card_lt_card hss
        omega

private lemma iterate_card_fixed_of_inflationary_sub {β : Type*} {U : Finset β}
    {f : Finset β → Finset β} (hf_sub : ∀ S ⊆ U, S ⊆ f S ∧ f S ⊆ U)
    (S₀ : Finset β) (hS₀ : S₀ ⊆ U) :
    f (f^[U.card] S₀) = f^[U.card] S₀ := by
  rcases iterate_fixed_or_card_ge_sub hf_sub S₀ hS₀ U.card with hfix | hcard
  · exact hfix
  · have hfkU : f^[U.card] S₀ ⊆ U :=
      (subset_iterate_of_inflationary_sub hf_sub S₀ hS₀ U.card).2
    have hinc := (hf_sub _ hfkU).1
    have hfin := (hf_sub _ hfkU).2
    have hcard_le : U.card ≤ (f (f^[U.card] S₀)).card :=
      hcard.trans (Finset.card_le_card hinc)
    have hfEqU : f (f^[U.card] S₀) = U :=
      Finset.eq_of_subset_of_card_le hfin hcard_le
    have hfkEqU : f^[U.card] S₀ = U :=
      Finset.eq_of_subset_of_card_le hfkU hcard
    rw [hfEqU, hfkEqU]

/-- Finite ambient subword universe of all nonempty contiguous subwords of words in `R`. -/
def wordSubwords {α : Type u} [DecidableEq α] (R : List (FreeMonoid α)) :
    Finset (FreeMonoid α) :=
  (((R.flatMap fun r ↦ r.toList.inits.flatMap List.tails).filter fun l ↦ l ≠ []).map
    ofList).toFinset

@[simp] theorem mem_wordSubwords_iff {α : Type u} [DecidableEq α] {R : List (FreeMonoid α)}
    {u : FreeMonoid α} :
    u ∈ wordSubwords R ↔ u ≠ 1 ∧ ∃ r ∈ R, u.toList <:+: r.toList := by
  simp only [wordSubwords, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_flatMap, List.mem_inits, List.mem_tails, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨l, ⟨⟨r, hr, p, hpr, hlp⟩, hlne⟩, rfl⟩
    refine ⟨fun h1 ↦ hlne (by simpa using congrArg toList h1), r, hr, ?_⟩
    rcases hpr with ⟨t, ht⟩
    rcases hlp with ⟨a, ha⟩
    refine ⟨a, t, ?_⟩
    rw [← ht, ← ha, toList_ofList]
  · rintro ⟨hu1, r, hr, ⟨a, b, hab⟩⟩
    refine ⟨u.toList, ⟨⟨r, hr, a ++ u.toList, ⟨b, by simpa [List.append_assoc] using hab⟩,
      ⟨a, rfl⟩⟩, fun h0 ↦ hu1 (FreeMonoid.ext h0)⟩, ofList_toList u⟩

/-- Lallement one-step extension predicate on `u ∈ U` relative to `S`: `u ∈ S` or `u` arises from
a pair of words `w₁, w₂ ∈ S` via overlap conditions `(ii)`, `(iii)`, or `(iv)`. -/
def lallementCanAdd {α : Type u}
    (U S : Finset (FreeMonoid α)) (u : FreeMonoid α) : Prop :=
  u ∈ S ∨ (u ∈ U ∧ ∃ w₁ ∈ S, ∃ w₂ ∈ S,
    (u.toList <+: w₁.toList ∧ u.toList <:+ w₂.toList ∧ (u ≠ w₁ ∨ u ≠ w₂)) ∨
    (u.toList <+: w₁.toList ∧ u.toList.length < w₁.toList.length ∧
      (w₁.toList.drop u.toList.length) <+: w₂.toList) ∨
    (u.toList <:+ w₁.toList ∧ u.toList.length < w₁.toList.length ∧
      (w₁.toList.take (w₁.toList.length - u.toList.length)) <:+ w₂.toList))

/-- Characterizing equivalence of `FreeMonoid.lallementCanAdd`. -/
theorem lallementCanAdd_iff {α : Type u}
    (U S : Finset (FreeMonoid α)) (u : FreeMonoid α) :
    lallementCanAdd U S u ↔
      u ∈ S ∨ (u ∈ U ∧ ∃ w₁ ∈ S, ∃ w₂ ∈ S,
        (u.toList <+: w₁.toList ∧ u.toList <:+ w₂.toList ∧ (u ≠ w₁ ∨ u ≠ w₂)) ∨
        (u.toList <+: w₁.toList ∧ u.toList.length < w₁.toList.length ∧
          (w₁.toList.drop u.toList.length) <+: w₂.toList) ∨
        (u.toList <:+ w₁.toList ∧ u.toList.length < w₁.toList.length ∧
          (w₁.toList.take (w₁.toList.length - u.toList.length)) <:+ w₂.toList)) :=
  Iff.rfl

/-- Decidability of `FreeMonoid.lallementCanAdd` over an alphabet with decidable equality. -/
instance instDecidableLallementCanAdd {α : Type u} [DecidableEq α]
    (U S : Finset (FreeMonoid α)) (u : FreeMonoid α) : Decidable (lallementCanAdd U S u) :=
  decidable_of_iff _ (lallementCanAdd_iff U S u).symm

/-- One inflationary Lallement overlap saturation step inside `U`. -/
def lallementStep {α : Type u} [DecidableEq α]
    (U S : Finset (FreeMonoid α)) : Finset (FreeMonoid α) :=
  S ∪ U.filter (lallementCanAdd U S)

@[simp] theorem mem_lallementStep_iff {α : Type u} [DecidableEq α]
    {U S : Finset (FreeMonoid α)} {u : FreeMonoid α} :
    u ∈ lallementStep U S ↔ u ∈ S ∨ (u ∈ U ∧ lallementCanAdd U S u) := by
  simp [lallementStep]

/-- Saturated finite set of overlap factors produced by iterating `lallementStep` starting from
`R.toFinset.filter (· ≠ 1)`. -/
def lallementSat {α : Type u} [DecidableEq α] (R : List (FreeMonoid α)) :
    Finset (FreeMonoid α) :=
  (lallementStep (wordSubwords R))^[ (wordSubwords R).card ] (R.toFinset.filter (· ≠ 1))

/-- **Lallement's algorithm**: filters `lallementSat R` to elements with no proper nonempty
prefix in `lallementSat R`. -/
def lallementCode {α : Type u} [DecidableEq α] (R : List (FreeMonoid α)) :
    Finset (FreeMonoid α) :=
  (lallementSat R).filter fun w ↦ ∀ u ∈ lallementSat R, u ≠ w → ¬ u.toList <+: w.toList

@[simp] theorem mem_lallementCode_iff {α : Type u} [DecidableEq α] {R : List (FreeMonoid α)}
    {w : FreeMonoid α} :
    w ∈ lallementCode R ↔
      w ∈ lallementSat R ∧ ∀ u ∈ lallementSat R, u ≠ w → ¬ u.toList <+: w.toList := by
  simp [lallementCode]

private lemma infix_of_prefix_infix {α : Type*} {x y z : List α}
    (hxy : x <+: y) (hyz : y <:+: z) : x <:+: z := by
  rcases hxy with ⟨b, rfl⟩
  rcases hyz with ⟨a, c, hac⟩
  exact ⟨a, b ++ c, by simpa [List.append_assoc] using hac⟩

private lemma infix_of_suffix_infix {α : Type*} {x y z : List α}
    (hxy : x <:+ y) (hyz : y <:+: z) : x <:+: z := by
  rcases hxy with ⟨a, rfl⟩
  rcases hyz with ⟨p, c, hpc⟩
  exact ⟨p ++ a, c, by simpa [List.append_assoc] using hpc⟩

private lemma r0_subset_wordSubwords {α : Type u} [DecidableEq α] (R : List (FreeMonoid α)) :
    R.toFinset.filter (· ≠ 1) ⊆ wordSubwords R := by
  intro r hr
  rw [Finset.mem_filter, List.mem_toFinset] at hr
  rw [mem_wordSubwords_iff]
  exact ⟨hr.2, r, hr.1, ⟨[], [], by simp⟩⟩

private lemma lallementStep_inflationary {α : Type u} [DecidableEq α]
    (U : Finset (FreeMonoid α)) :
    ∀ S ⊆ U, S ⊆ lallementStep U S ∧ lallementStep U S ⊆ U := by
  intro S hSU
  refine ⟨Finset.subset_union_left, Finset.union_subset hSU (Finset.filter_subset _ U)⟩

private lemma lallementSat_subset_wordSubwords {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid α)) :
    lallementSat R ⊆ wordSubwords R :=
  (subset_iterate_of_inflationary_sub (lallementStep_inflationary (wordSubwords R))
    (R.toFinset.filter (· ≠ 1)) (r0_subset_wordSubwords R) (wordSubwords R).card).2

private lemma r0_subset_lallementSat {α : Type u} [DecidableEq α] (R : List (FreeMonoid α)) :
    R.toFinset.filter (· ≠ 1) ⊆ lallementSat R :=
  (subset_iterate_of_inflationary_sub (lallementStep_inflationary (wordSubwords R))
    (R.toFinset.filter (· ≠ 1)) (r0_subset_wordSubwords R) (wordSubwords R).card).1

private lemma lallementSat_fixed {α : Type u} [DecidableEq α] (R : List (FreeMonoid α)) :
    lallementStep (wordSubwords R) (lallementSat R) = lallementSat R :=
  iterate_card_fixed_of_inflationary_sub (lallementStep_inflationary (wordSubwords R))
    (R.toFinset.filter (· ≠ 1)) (r0_subset_wordSubwords R)

private lemma one_not_mem_lallementSat {α : Type u} [DecidableEq α] (R : List (FreeMonoid α)) :
    (1 : FreeMonoid α) ∉ lallementSat R := by
  intro h1
  exact ((mem_wordSubwords_iff).mp (lallementSat_subset_wordSubwords R h1)).1 rfl

private lemma mem_lallementSat_of_canAdd {α : Type u} [DecidableEq α] {R : List (FreeMonoid α)}
    {u : FreeMonoid α} (huU : u ∈ wordSubwords R)
    (hadd : lallementCanAdd (wordSubwords R) (lallementSat R) u) :
    u ∈ lallementSat R := by
  rw [← lallementSat_fixed R, lallementStep, Finset.mem_union, Finset.mem_filter]
  exact Or.inr ⟨huU, hadd⟩

private lemma lallementSat_closed_ii {α : Type u} [DecidableEq α] {R : List (FreeMonoid α)}
    {u v v' : FreeMonoid α} (hu : u ≠ 1) (hvv : v ≠ 1 ∨ v' ≠ 1)
    (h1 : u * v ∈ lallementSat R) (h2 : v' * u ∈ lallementSat R) :
    u ∈ lallementSat R := by
  have hw1 : u * v ∈ wordSubwords R := lallementSat_subset_wordSubwords R h1
  rcases mem_wordSubwords_iff.mp hw1 with ⟨_, r, hr, hinf⟩
  have huU : u ∈ wordSubwords R :=
    mem_wordSubwords_iff.mpr
      ⟨hu, r, hr, infix_of_prefix_infix ⟨v.toList, by rw [toList_mul]⟩ hinf⟩
  refine mem_lallementSat_of_canAdd huU
    (Or.inr ⟨huU, u * v, h1, v' * u, h2, Or.inl ⟨?_, ?_, ?_⟩⟩)
  · exact ⟨v.toList, by rw [toList_mul]⟩
  · exact ⟨v'.toList, by rw [toList_mul]⟩
  · rcases hvv with hv | hv'
    · left; intro heq; apply hv
      have := congrArg (fun w : FreeMonoid α ↦ w.toList.length) heq
      rw [toList_mul, List.length_append] at this
      exact FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    · right; intro heq; apply hv'
      have := congrArg (fun w : FreeMonoid α ↦ w.toList.length) heq
      rw [toList_mul, List.length_append] at this
      exact FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))

private lemma lallementSat_closed_iii {α : Type u} [DecidableEq α] {R : List (FreeMonoid α)}
    {u v v' : FreeMonoid α} (hu : u ≠ 1) (hv : v ≠ 1)
    (h1 : u * v ∈ lallementSat R) (h2 : v * v' ∈ lallementSat R) :
    u ∈ lallementSat R := by
  have hw1 : u * v ∈ wordSubwords R := lallementSat_subset_wordSubwords R h1
  rcases mem_wordSubwords_iff.mp hw1 with ⟨_, r, hr, hinf⟩
  have huU : u ∈ wordSubwords R :=
    mem_wordSubwords_iff.mpr
      ⟨hu, r, hr, infix_of_prefix_infix ⟨v.toList, by rw [toList_mul]⟩ hinf⟩
  refine mem_lallementSat_of_canAdd huU
    (Or.inr ⟨huU, u * v, h1, v * v', h2, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩)
  · exact ⟨v.toList, by rw [toList_mul]⟩
  · have hvpos : 0 < v.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hv (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
    rw [toList_mul, List.length_append]; omega
  · have hdrop : (u * v).toList.drop u.toList.length = v.toList := by
      rw [toList_mul, List.drop_left]
    rw [hdrop]; exact ⟨v'.toList, by rw [toList_mul]⟩

private lemma lallementSat_closed_iv {α : Type u} [DecidableEq α] {R : List (FreeMonoid α)}
    {u v v' : FreeMonoid α} (hu : u ≠ 1) (hv' : v' ≠ 1)
    (h1 : v' * u ∈ lallementSat R) (h2 : v * v' ∈ lallementSat R) :
    u ∈ lallementSat R := by
  have hw1 : v' * u ∈ wordSubwords R := lallementSat_subset_wordSubwords R h1
  rcases mem_wordSubwords_iff.mp hw1 with ⟨_, r, hr, hinf⟩
  have huU : u ∈ wordSubwords R :=
    mem_wordSubwords_iff.mpr
      ⟨hu, r, hr, infix_of_suffix_infix ⟨v'.toList, by rw [toList_mul]⟩ hinf⟩
  refine mem_lallementSat_of_canAdd huU
    (Or.inr ⟨huU, v' * u, h1, v * v', h2, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩)
  · exact ⟨v'.toList, by rw [toList_mul]⟩
  · have hvpos : 0 < v'.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hv' (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
    rw [toList_mul, List.length_append]; omega
  · have htake : (v' * u).toList.take ((v' * u).toList.length - u.toList.length) = v'.toList := by
      rw [toList_mul, List.length_append, Nat.add_sub_cancel, List.take_left]
    rw [htake]; exact ⟨v.toList, by rw [toList_mul]⟩

private lemma lallementStep_subset_adjanClosure {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid α)} {S : Finset (FreeMonoid α)}
    (hS : (S : Set (FreeMonoid α)) ⊆ (adjanClosure {r | r ∈ R} : Set (FreeMonoid α))) :
    (lallementStep (wordSubwords R) S : Set (FreeMonoid α)) ⊆
      (adjanClosure {r | r ∈ R} : Set (FreeMonoid α)) := by
  intro u hu
  rw [Finset.mem_coe, lallementStep, Finset.mem_union, Finset.mem_filter] at hu
  rcases hu with huS | ⟨_, hadd⟩
  · exact hS huS
  · rcases hadd with huS | ⟨_, w₁, hw₁, w₂, hw₂, hcase⟩
    · exact hS huS
    · have hw₁A : w₁ ∈ adjanClosure {r | r ∈ R} := hS hw₁
      have hw₂A : w₂ ∈ adjanClosure {r | r ∈ R} := hS hw₂
      have hA := hasPropertyA_adjanClosure ({r : FreeMonoid α | r ∈ R})
      rcases hcase with ⟨⟨vl, hvl⟩, ⟨v'l, hv'l⟩, _⟩ |
          ⟨⟨vl, hvl⟩, _, ⟨v'l, hv'l⟩⟩ | ⟨⟨v'l, hv'l⟩, _, ⟨vl, hvl⟩⟩
      · have heq1 : u * ofList vl = w₁ := FreeMonoid.ext (by simpa using hvl)
        have heq2 : ofList v'l * u = w₂ := FreeMonoid.ext (by simpa using hv'l)
        exact (hA (ofList v'l) u (ofList vl) (heq2 ▸ hw₂A) (heq1 ▸ hw₁A)).2.1
      · have heq1 : u * ofList (w₁.toList.drop u.toList.length) = w₁ := by
          apply FreeMonoid.ext
          rw [toList_mul, toList_ofList, ← hvl, List.drop_left]
        have heq2 : ofList (w₁.toList.drop u.toList.length) * ofList v'l = w₂ := by
          apply FreeMonoid.ext
          simpa [toList_mul] using hv'l
        have hm1 : u * ofList (w₁.toList.drop u.toList.length) ∈ adjanClosure {r | r ∈ R} := by
          rw [heq1]; exact hw₁A
        have hm2 : ofList (w₁.toList.drop u.toList.length) * ofList v'l ∈
            adjanClosure {r | r ∈ R} := by
          rw [heq2]; exact hw₂A
        exact (hA u (ofList (w₁.toList.drop u.toList.length)) (ofList v'l) hm1 hm2).1
      · have heq1 : ofList (w₁.toList.take (w₁.toList.length - u.toList.length)) * u = w₁ := by
          apply FreeMonoid.ext
          rw [toList_mul, toList_ofList, ← hv'l, List.length_append, Nat.add_sub_cancel,
            List.take_left]
        have heq2 : ofList vl * ofList (w₁.toList.take (w₁.toList.length - u.toList.length)) =
            w₂ := by
          apply FreeMonoid.ext
          simpa [toList_mul] using hvl
        have hm1 : ofList vl * ofList (w₁.toList.take (w₁.toList.length - u.toList.length)) ∈
            adjanClosure {r | r ∈ R} := by
          rw [heq2]; exact hw₂A
        have hm2 : ofList (w₁.toList.take (w₁.toList.length - u.toList.length)) * u ∈
            adjanClosure {r | r ∈ R} := by
          rw [heq1]; exact hw₁A
        exact (hA (ofList vl) (ofList (w₁.toList.take (w₁.toList.length - u.toList.length))) u
          hm1 hm2).2.2

private lemma lallementSat_subset_adjanClosure {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid α)) :
    (lallementSat R : Set (FreeMonoid α)) ⊆
      (adjanClosure {r | r ∈ R} : Set (FreeMonoid α)) := by
  have hbase : ((R.toFinset.filter (· ≠ 1) : Finset (FreeMonoid α)) : Set (FreeMonoid α)) ⊆
      (adjanClosure {r | r ∈ R} : Set (FreeMonoid α)) := by
    intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hr
    exact subset_adjanClosure _ hr.1
  have hiter : ∀ k, (((lallementStep (wordSubwords R))^[k]
      (R.toFinset.filter (· ≠ 1)) : Finset (FreeMonoid α)) : Set (FreeMonoid α)) ⊆
      (adjanClosure {r | r ∈ R} : Set (FreeMonoid α)) := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact lallementStep_subset_adjanClosure ih
  exact hiter (wordSubwords R).card

private lemma prod_list_mem_closure_of_mem {α : Type*} {S : Set (FreeMonoid α)}
    {L : List (FreeMonoid α)} (hL : ∀ x ∈ L, x ∈ S) : L.prod ∈ Submonoid.closure S := by
  induction L with
  | nil => rw [List.prod_nil]; exact Submonoid.one_mem _
  | cons x xs ih =>
    rw [List.prod_cons]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure (hL x List.mem_cons_self))
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))

private lemma exists_list_of_mem_closure {α : Type*} {S : Set (FreeMonoid α)}
    {w : FreeMonoid α} (hw : w ∈ Submonoid.closure S) :
    ∃ L : List (FreeMonoid α), (∀ x ∈ L, x ∈ S) ∧ L.prod = w := by
  induction hw using Submonoid.closure_induction with
  | mem x hx => exact ⟨[x], fun y hy ↦ (List.mem_singleton.mp hy) ▸ hx, by simp⟩
  | one => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | mul _ _ _ _ ihx ihy =>
    rcases ihx with ⟨L₁, hL₁, rfl⟩
    rcases ihy with ⟨L₂, hL₂, rfl⟩
    exact ⟨L₁ ++ L₂, fun x hx ↦ (List.mem_append.mp hx).elim (hL₁ x) (hL₂ x), List.prod_append⟩

private lemma split_list_prod_at_prefix {α : Type*} {L : List (FreeMonoid α)}
    {t z : FreeMonoid α} (htz : t * z = L.prod) (ht1 : t ≠ 1) :
    ∃ (P : List (FreeMonoid α)) (w : FreeMonoid α) (Q : List (FreeMonoid α))
      (s r : FreeMonoid α),
      L = P ++ w :: Q ∧ t = P.prod * s ∧ w = s * r ∧ s ≠ 1 ∧ r * Q.prod = z := by
  induction L generalizing t with
  | nil =>
    rw [List.prod_nil] at htz
    exfalso; apply ht1
    have hlen := congrArg (fun x : FreeMonoid α ↦ x.toList.length) htz
    rw [toList_mul, toList_one, List.length_append, List.length_nil] at hlen
    exact FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  | cons w₁ ws ih =>
    rw [List.prod_cons] at htz
    rcases PaperLib.FreeMonoid.levi_prefix_or htz with ⟨r, h1, h2⟩ | ⟨m, rfl, hm⟩
    · refine ⟨[], w₁, ws, t, r, rfl, by simp, h1, ht1, ?_⟩
      simpa only [mul_assoc] using h2.symm
    · by_cases hm1 : m = 1
      · subst hm1; rw [mul_one] at ht1 ⊢
        refine ⟨[], w₁, ws, w₁, 1, rfl, by simp, (mul_one w₁).symm, ht1, ?_⟩
        simpa only [one_mul] using hm
      · rcases ih hm.symm hm1 with ⟨P, w, Q, s, r, hL, hmP, hw, hs, hrQ⟩
        refine ⟨w₁ :: P, w, Q, s, r, by rw [hL]; rfl, ?_, hw, hs, hrQ⟩
        rw [List.prod_cons, mul_assoc, ← hmP]

private lemma eq_one_of_toList_length_zero {α : Type*} {w : FreeMonoid α}
    (h : w.toList.length = 0) : w = 1 :=
  FreeMonoid.ext (by simpa using List.length_eq_zero_iff.mp h)

private lemma toList_length_mul {α : Type*} (x y : FreeMonoid α) :
    (x * y).toList.length = x.toList.length + y.toList.length := by
  rw [toList_mul, List.length_append]

private lemma toList_length_prod_cons {α : Type*} (x : FreeMonoid α) (xs : List (FreeMonoid α)) :
    (x :: xs).prod.toList.length = x.toList.length + xs.prod.toList.length := by
  rw [List.prod_cons, toList_length_mul]

private lemma mem_closure_right_of_lallement_closed {α : Type*} {S : Set (FreeMonoid α)}
    (h1S : (1 : FreeMonoid α) ∉ S)
    (hiv : ∀ {u v v'}, u ≠ 1 → v' ≠ 1 → v' * u ∈ S → v * v' ∈ S → u ∈ S) :
    ∀ n : ℕ, ∀ L₁ L₂ : List (FreeMonoid α),
      (∀ x ∈ L₁, x ∈ S) → (∀ x ∈ L₂, x ∈ S) →
      L₁.prod.toList.length + L₂.prod.toList.length ≤ n →
      ∀ b c : FreeMonoid α, L₁.prod = b → L₂.prod = b * c →
      c ∈ Submonoid.closure S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L₁ L₂ hL₁ hL₂ hlen b c hb hbc
    rcases L₁ with _ | ⟨w₁, ws₁⟩
    · rw [List.prod_nil] at hb; subst hb; rw [one_mul] at hbc
      exact hbc ▸ prod_list_mem_closure_of_mem hL₂
    · rcases L₂ with _ | ⟨w₂, ws₂⟩
      · rw [List.prod_nil] at hbc
        have hc_e : c = 1 := eq_one_of_toList_length_zero <| by
          have hbc_len := congrArg (fun x : FreeMonoid α ↦ x.toList.length) hbc
          rw [toList_length_mul, toList_one, List.length_nil] at hbc_len; omega
        rw [hc_e]; exact Submonoid.one_mem _
      · have hw₁S : w₁ ∈ S := hL₁ w₁ List.mem_cons_self
        have hw₂S : w₂ ∈ S := hL₂ w₂ List.mem_cons_self
        have hws₁S : ∀ x ∈ ws₁, x ∈ S := fun x hx ↦ hL₁ x (List.mem_cons_of_mem _ hx)
        have hws₂S : ∀ x ∈ ws₂, x ∈ S := fun x hx ↦ hL₂ x (List.mem_cons_of_mem _ hx)
        have heq : w₁ * (ws₁.prod * c) = w₂ * ws₂.prod := by
          rw [← mul_assoc, ← List.prod_cons, hb, ← hbc, List.prod_cons]
        have hw₁_pos : 0 < w₁.toList.length :=
          Nat.pos_of_ne_zero fun h0 ↦ h1S (eq_one_of_toList_length_zero h0 ▸ hw₁S)
        have hw₂_pos : 0 < w₂.toList.length :=
          Nat.pos_of_ne_zero fun h0 ↦ h1S (eq_one_of_toList_length_zero h0 ▸ hw₂S)
        rcases PaperLib.FreeMonoid.levi_prefix_or heq with ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
        · by_cases hm1 : m = 1
          · subst hm1; simp only [mul_one] at heq hlen ⊢
            have hm' : ws₁.prod * c = ws₂.prod := mul_left_cancel heq
            have hlt : ws₁.prod.toList.length + ws₂.prod.toList.length < n := by
              rw [toList_length_prod_cons, toList_length_prod_cons] at hlen; omega
            exact ih _ hlt ws₁ ws₂ hws₁S hws₂S le_rfl ws₁.prod c rfl hm'.symm
          · have hmS : m ∈ S := hiv hm1 (fun h ↦ h1S (h ▸ hw₁S)) hw₂S (by rw [one_mul]; exact hw₁S)
            have hL₂' : ∀ x ∈ (m :: ws₂), x ∈ S := fun x hx ↦
              (List.mem_cons.mp hx).elim (· ▸ hmS) (hws₂S x)
            have hlt : ws₁.prod.toList.length + (m :: ws₂).prod.toList.length < n := by
              rw [toList_length_prod_cons, toList_length_prod_cons, toList_length_mul] at hlen
              rw [toList_length_prod_cons]
              omega
            exact ih _ hlt ws₁ (m :: ws₂) hws₁S hL₂' le_rfl ws₁.prod c rfl
              (by rw [List.prod_cons, hm])
        · by_cases hm1 : m = 1
          · subst hm1; simp only [mul_one] at heq hlen ⊢
            have hm' : ws₁.prod * c = ws₂.prod := mul_left_cancel heq
            have hlt : ws₁.prod.toList.length + ws₂.prod.toList.length < n := by
              rw [toList_length_prod_cons, toList_length_prod_cons] at hlen; omega
            exact ih _ hlt ws₁ ws₂ hws₁S hws₂S le_rfl ws₁.prod c rfl hm'.symm
          · have hmS : m ∈ S := hiv hm1 (fun h ↦ h1S (h ▸ hw₂S)) hw₁S (by rw [one_mul]; exact hw₂S)
            have hL₁' : ∀ x ∈ (m :: ws₁), x ∈ S := fun x hx ↦
              (List.mem_cons.mp hx).elim (· ▸ hmS) (hws₁S x)
            have hlt : (m :: ws₁).prod.toList.length + ws₂.prod.toList.length < n := by
              rw [toList_length_prod_cons, toList_length_prod_cons, toList_length_mul] at hlen
              rw [toList_length_prod_cons]
              omega
            exact ih _ hlt (m :: ws₁) ws₂ hL₁' hws₂S le_rfl (m * ws₁.prod) c
              (by rw [List.prod_cons]) (by rw [hm, mul_assoc])

private def revWord {α : Type*} (w : FreeMonoid α) : FreeMonoid α :=
  ofList w.toList.reverse

@[simp] private lemma revWord_revWord {α : Type*} (w : FreeMonoid α) : revWord (revWord w) = w :=
  FreeMonoid.ext (by simp [revWord])

@[simp] private lemma revWord_one {α : Type*} : revWord (1 : FreeMonoid α) = 1 := rfl

@[simp] private lemma revWord_mul {α : Type*} (u v : FreeMonoid α) :
    revWord (u * v) = revWord v * revWord u :=
  FreeMonoid.ext (by simp [revWord])

@[simp] private lemma revWord_eq_one_iff {α : Type*} {w : FreeMonoid α} :
    revWord w = 1 ↔ w = 1 :=
  ⟨fun h ↦ by simpa using congrArg revWord h, fun h ↦ by simp [h]⟩

private lemma hasPropertyA_of_lallement_closed {α : Type*} {S : Set (FreeMonoid α)}
    (h1S : (1 : FreeMonoid α) ∉ S)
    (hii : ∀ {u v v'}, u ≠ 1 → (v ≠ 1 ∨ v' ≠ 1) → u * v ∈ S → v' * u ∈ S → u ∈ S)
    (hiii : ∀ {u v v'}, u ≠ 1 → v ≠ 1 → u * v ∈ S → v * v' ∈ S → u ∈ S)
    (hiv : ∀ {u v v'}, u ≠ 1 → v' ≠ 1 → v' * u ∈ S → v * v' ∈ S → u ∈ S) :
    HasPropertyA (Submonoid.closure S) := by
  have hright : ∀ {b c : FreeMonoid α}, b ∈ Submonoid.closure S → b * c ∈ Submonoid.closure S →
      c ∈ Submonoid.closure S := by
    intro b c hb hbc
    obtain ⟨L₁, hL₁, hL₁p⟩ := exists_list_of_mem_closure hb
    obtain ⟨L₂, hL₂, hL₂p⟩ := exists_list_of_mem_closure hbc
    exact mem_closure_right_of_lallement_closed h1S hiv
      (L₁.prod.toList.length + L₂.prod.toList.length) L₁ L₂ hL₁ hL₂ le_rfl b c hL₁p hL₂p
  have hleft : ∀ {a b : FreeMonoid α}, a * b ∈ Submonoid.closure S → b ∈ Submonoid.closure S →
      a ∈ Submonoid.closure S := by
    intro a b hab hb
    let Srev : Set (FreeMonoid α) := revWord '' S
    have h1Srev : (1 : FreeMonoid α) ∉ Srev := by
      rintro ⟨x, hx, hx1⟩
      exact h1S (revWord_eq_one_iff.mp hx1 ▸ hx)
    have hivrev : ∀ {u v v' : FreeMonoid α},
        u ≠ 1 → v' ≠ 1 → v' * u ∈ Srev → v * v' ∈ Srev → u ∈ Srev := by
      rintro u v v' hu hv' ⟨x, hx, hx_eq⟩ ⟨y, hy, hy_eq⟩
      have hx' : revWord u * revWord v' = x := by
        rw [← revWord_mul, ← hx_eq, revWord_revWord]
      have hy' : revWord v' * revWord v = y := by
        rw [← revWord_mul, ← hy_eq, revWord_revWord]
      refine ⟨revWord u, hiii (by simpa) (by simpa) (hx'.symm ▸ hx) (hy'.symm ▸ hy), by simp⟩
    have hmem_rev : ∀ {z : FreeMonoid α}, z ∈ Submonoid.closure S →
        revWord z ∈ Submonoid.closure Srev := by
      intro z hz
      induction hz using Submonoid.closure_induction with
      | mem x hx => exact Submonoid.subset_closure ⟨x, hx, rfl⟩
      | one => simp
      | mul x y _ _ ihx ihy =>
        rw [revWord_mul]; exact Submonoid.mul_mem _ ihy ihx
    have hrev_b : revWord b ∈ Submonoid.closure Srev := hmem_rev hb
    have hrev_ba : revWord b * revWord a ∈ Submonoid.closure Srev := by
      rw [← revWord_mul]; exact hmem_rev hab
    obtain ⟨L₁, hL₁, hL₁p⟩ := exists_list_of_mem_closure hrev_b
    obtain ⟨L₂, hL₂, hL₂p⟩ := exists_list_of_mem_closure hrev_ba
    have ha_rev : revWord a ∈ Submonoid.closure Srev :=
      mem_closure_right_of_lallement_closed h1Srev hivrev
        (L₁.prod.toList.length + L₂.prod.toList.length) L₁ L₂ hL₁ hL₂ le_rfl
        (revWord b) (revWord a) hL₁p hL₂p
    have hback : ∀ {z : FreeMonoid α}, z ∈ Submonoid.closure Srev →
        revWord z ∈ Submonoid.closure S := by
      intro z hz
      induction hz using Submonoid.closure_induction with
      | mem _ hx => rcases hx with ⟨x, hx, rfl⟩; simpa using Submonoid.subset_closure hx
      | one => simp
      | mul x y _ _ ihx ihy => rw [revWord_mul]; exact Submonoid.mul_mem _ ihy ihx
    simpa using hback ha_rev
  have hmain : ∀ n : ℕ, ∀ L₁ L₂ : List (FreeMonoid α),
      (∀ x ∈ L₁, x ∈ S) → (∀ x ∈ L₂, x ∈ S) →
      L₁.prod.toList.length + L₂.prod.toList.length ≤ n →
      ∀ a b c : FreeMonoid α, L₁.prod = a * b → L₂.prod = b * c →
      a ∈ Submonoid.closure S ∧ b ∈ Submonoid.closure S ∧ c ∈ Submonoid.closure S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L₁ L₂ hL₁ hL₂ hlen a b c hab hbc
      by_cases ha1 : a = 1
      · subst ha1; rw [one_mul] at hab
        have hbC : b ∈ Submonoid.closure S := hab ▸ prod_list_mem_closure_of_mem hL₁
        have hcC : c ∈ Submonoid.closure S := hright hbC (hbc ▸ prod_list_mem_closure_of_mem hL₂)
        exact ⟨Submonoid.one_mem _, hbC, hcC⟩
      · by_cases hc1 : c = 1
        · subst hc1; rw [mul_one] at hbc
          have hbC : b ∈ Submonoid.closure S := hbc ▸ prod_list_mem_closure_of_mem hL₂
          have haC : a ∈ Submonoid.closure S :=
            hleft (hab ▸ prod_list_mem_closure_of_mem hL₁) hbC
          exact ⟨haC, hbC, Submonoid.one_mem _⟩
        · by_cases hb1 : b = 1
          · subst hb1; rw [mul_one] at hab; rw [one_mul] at hbc
            exact ⟨hab ▸ prod_list_mem_closure_of_mem hL₁, Submonoid.one_mem _,
              hbc ▸ prod_list_mem_closure_of_mem hL₂⟩
          · rcases L₁ with _ | ⟨w₁, ws₁⟩
            · rw [List.prod_nil] at hab
              exfalso; apply ha1
              refine eq_one_of_toList_length_zero ?_
              have ha' := congrArg (fun x : FreeMonoid α ↦ x.toList.length) hab
              rw [toList_one, List.length_nil, toList_length_mul] at ha'; omega
            · have hw₁S : w₁ ∈ S := hL₁ w₁ List.mem_cons_self
              have hws₁S : ∀ x ∈ ws₁, x ∈ S := fun x hx ↦ hL₁ x (List.mem_cons_of_mem _ hx)
              have hw₁_pos : 0 < w₁.toList.length :=
                Nat.pos_of_ne_zero fun h0 ↦ h1S (eq_one_of_toList_length_zero h0 ▸ hw₁S)
              rw [List.prod_cons] at hab
              rcases PaperLib.FreeMonoid.levi_prefix_or hab with ⟨a', ha, hws⟩ | ⟨t, rfl, ht⟩
              · have hlt : ws₁.prod.toList.length + L₂.prod.toList.length < n := by
                  rw [toList_length_prod_cons] at hlen; omega
                obtain ⟨ha'C, hbC, hcC⟩ := ih _ hlt ws₁ L₂ hws₁S hL₂ le_rfl a' b c hws hbc
                exact ⟨ha ▸ Submonoid.mul_mem _ (Submonoid.subset_closure hw₁S) ha'C, hbC, hcC⟩
              · by_cases ht1 : t = 1
                · subst ht1
                  rw [mul_one] at hw₁_pos hw₁S hlen
                  have hlt : ws₁.prod.toList.length + L₂.prod.toList.length < n := by
                    rw [toList_length_prod_cons] at hlen; omega
                  have ⟨_, hbC, hcC⟩ :=
                    ih _ hlt ws₁ L₂ hws₁S hL₂ le_rfl 1 b c (by simpa [one_mul] using ht.symm) hbc
                  exact ⟨Submonoid.subset_closure hw₁S, hbC, hcC⟩
                · have htb : t * (ws₁.prod * c) = L₂.prod := by
                    rw [← mul_assoc, ← ht, hbc]
                  obtain ⟨P, w_j, Q, s, r, hL₂eq, htP, hwj, hs1, _⟩ :=
                    split_list_prod_at_prefix htb ht1
                  have hP_S : ∀ x ∈ P, x ∈ S := fun x hx ↦
                    hL₂ x (hL₂eq ▸ List.mem_append_left _ hx)
                  have hwj_S : w_j ∈ S :=
                    hL₂ w_j (hL₂eq ▸ List.mem_append_right _ List.mem_cons_self)
                  have hwj_full : (a * P.prod) * s ∈ S := by
                    simpa only [mul_assoc, ← htP] using hw₁S
                  have hap_ne : a * P.prod ≠ 1 := fun h ↦ ha1 <| eq_one_of_toList_length_zero <| by
                    have hl := congrArg (fun x : FreeMonoid α ↦ x.toList.length) h
                    rw [toList_length_mul, toList_one, List.length_nil] at hl; omega
                  have hap_S : a * P.prod ∈ S := hiii hap_ne hs1 hwj_full (hwj ▸ hwj_S)
                  have hs_S : s ∈ S := hii hs1 (Or.inr hap_ne) (hwj ▸ hwj_S) hwj_full
                  have haC : a ∈ Submonoid.closure S := by
                    rcases P with _ | ⟨p₀, ps⟩
                    · rw [List.prod_nil, mul_one] at hap_S; exact Submonoid.subset_closure hap_S
                    · have hlt_ap : [a * (p₀ :: ps).prod].prod.toList.length +
                          (p₀ :: ps).prod.toList.length < n := by
                        have hlen_t : (p₀ :: ps).prod.toList.length < t.toList.length := by
                          have hl := congrArg (fun x : FreeMonoid α ↦ x.toList.length) htP
                          have hspos : 0 < s.toList.length :=
                            Nat.pos_of_ne_zero fun h0 ↦ hs1 (eq_one_of_toList_length_zero h0)
                          rw [toList_length_mul] at hl; omega
                        have hlen_sum : a.toList.length + t.toList.length +
                            ws₁.prod.toList.length + L₂.prod.toList.length ≤ n := by
                          rw [toList_length_prod_cons, toList_length_mul] at hlen; exact hlen
                        have hlen_P2 : (p₀ :: ps).prod.toList.length < L₂.prod.toList.length := by
                          rw [hL₂eq, List.prod_append, toList_length_mul,
                            toList_length_prod_cons w_j Q]
                          have hwjpos : 0 < w_j.toList.length :=
                            Nat.pos_of_ne_zero fun h0 ↦
                              h1S (eq_one_of_toList_length_zero h0 ▸ hwj_S)
                          omega
                        rw [List.prod_singleton, toList_length_mul]; omega
                      have hLap : ∀ x ∈ [a * (p₀ :: ps).prod], x ∈ S := fun x hx ↦
                        (List.mem_singleton.mp hx) ▸ hap_S
                      exact (ih _ hlt_ap [a * (p₀ :: ps).prod] (p₀ :: ps) hLap hP_S le_rfl
                        a (p₀ :: ps).prod 1 (by simp) (mul_one _).symm).1
                  have hL₁b : ∀ x ∈ P ++ [s] ++ ws₁, x ∈ S := fun x hx ↦ by
                    rcases List.mem_append.mp hx with hx1 | hx2
                    · rcases List.mem_append.mp hx1 with hxp | hxs
                      · exact hP_S x hxp
                      · exact (List.mem_singleton.mp hxs) ▸ hs_S
                    · exact hws₁S x hx2
                  have hprod_b : (P ++ [s] ++ ws₁).prod = 1 * b := by
                    rw [List.prod_append, List.prod_append, List.prod_singleton,
                      ← htP, one_mul, ← ht]
                  have hlt_b :
                      (P ++ [s] ++ ws₁).prod.toList.length + L₂.prod.toList.length < n := by
                    rw [hprod_b, one_mul]
                    have hapos : 0 < a.toList.length :=
                      Nat.pos_of_ne_zero fun h0 ↦ ha1 (eq_one_of_toList_length_zero h0)
                    have hb_len : a.toList.length + b.toList.length =
                        (a * t).toList.length + ws₁.prod.toList.length := by
                      rw [← toList_length_mul, ← hab, toList_length_mul]
                    rw [toList_length_prod_cons] at hlen
                    omega
                  have ⟨_, hbC, hcC⟩ :=
                    ih _ hlt_b (P ++ [s] ++ ws₁) L₂ hL₁b hL₂ le_rfl 1 b c hprod_b hbc
                  exact ⟨haC, hbC, hcC⟩
  intro a b c hab hbc
  obtain ⟨L₁, hL₁, hL₁p⟩ := exists_list_of_mem_closure hab
  obtain ⟨L₂, hL₂, hL₂p⟩ := exists_list_of_mem_closure hbc
  exact hmain (L₁.prod.toList.length + L₂.prod.toList.length) L₁ L₂ hL₁ hL₂ le_rfl a b c
    hL₁p hL₂p

private lemma adjanClosure_eq_closure_lallementSat {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid α)) :
    adjanClosure {r | r ∈ R} = Submonoid.closure (lallementSat R : Set (FreeMonoid α)) := by
  have hA : HasPropertyA (Submonoid.closure (lallementSat R : Set (FreeMonoid α))) :=
    hasPropertyA_of_lallement_closed (one_not_mem_lallementSat R)
      (fun hu hvv h1 h2 ↦ lallementSat_closed_ii hu hvv h1 h2)
      (fun hu hv h1 h2 ↦ lallementSat_closed_iii hu hv h1 h2)
      (fun hu hv' h1 h2 ↦ lallementSat_closed_iv hu hv' h1 h2)
  apply le_antisymm
  · rw [adjanClosure_le_iff hA]
    intro r hr
    by_cases hr1 : r = 1
    · rw [hr1]; exact Submonoid.one_mem _
    · exact Submonoid.subset_closure (r0_subset_lallementSat R
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, hr1⟩))
  · rw [Submonoid.closure_le]
    exact lallementSat_subset_adjanClosure R

/-- **Soundness and completeness of Lallement's overlap algorithm** (proved under standard Lean
axioms): for any finite relator list `R : List (FreeMonoid α)`, `lallementCode R` computes the exact
finite biprefix code `adjanCode {r | r ∈ R}`. -/
theorem lallementCode_eq_adjanCode {α : Type u} [DecidableEq α] (R : List (FreeMonoid α)) :
    (lallementCode R : Set (FreeMonoid α)) = adjanCode {r | r ∈ R} := by
  rw [adjanCode_def, adjanClosure_eq_closure_lallementSat R]
  have hA := hasPropertyA_of_lallement_closed (one_not_mem_lallementSat R)
    (fun hu hvv h1 h2 ↦ lallementSat_closed_ii hu hvv h1 h2)
    (fun hu hv h1 h2 ↦ lallementSat_closed_iii hu hv h1 h2)
    (fun hu hv' h1 h2 ↦ lallementSat_closed_iv hu hv' h1 h2)
  have h1S := one_not_mem_lallementSat R
  ext w
  rw [Finset.mem_coe, lallementCode, Finset.mem_filter, mem_irreducibleBase_iff]
  constructor
  · rintro ⟨hwS, hmin⟩
    have hw1 : w ≠ 1 := fun h ↦ h1S (h ▸ hwS)
    refine ⟨Submonoid.subset_closure hwS, hw1, fun p q hpq hpC hqC ↦ ?_⟩
    by_cases hp1 : p = 1
    · exact Or.inl hp1
    · right
      obtain ⟨L, hL, hLp⟩ := exists_list_of_mem_closure hpC
      rcases L with _ | ⟨u, us⟩
      · exact False.elim (hp1 hLp.symm)
      · have huS : u ∈ lallementSat R := hL u List.mem_cons_self
        have hpref : u.toList <+: w.toList := by
          refine ⟨(us.prod * q).toList, ?_⟩
          rw [← toList_mul, ← mul_assoc, ← List.prod_cons, hLp, ← hpq]
        have huw : u = w := by
          by_contra hne
          exact hmin u huS hne hpref
        subst huw
        have hu_eq : u = u * (us.prod * q) := by
          calc u = p * q := hpq
            _ = (u :: us).prod * q := by rw [hLp]
            _ = u * (us.prod * q) := by rw [List.prod_cons, mul_assoc]
        have hlen := congrArg (fun x : FreeMonoid α ↦ x.toList.length) hu_eq
        rw [toList_length_mul, toList_length_mul] at hlen
        exact eq_one_of_toList_length_zero (by omega)
  · rintro ⟨hwC, hw1, hirr⟩
    obtain ⟨L, hL, hLp⟩ := exists_list_of_mem_closure hwC
    have hwS : w ∈ lallementSat R := by
      rcases L with _ | ⟨u, _ | ⟨v, vs⟩⟩
      · exact False.elim (hw1 hLp.symm)
      · rw [List.prod_cons, List.prod_nil, mul_one] at hLp
        exact hLp ▸ hL u List.mem_cons_self
      · have hu1 : u ≠ 1 := fun h ↦ h1S (h ▸ hL u List.mem_cons_self)
        have hvs1 : (v :: vs).prod ≠ 1 := fun h ↦ h1S <| by
          have hv0 : v.toList.length = 0 := by
            have hlen := congrArg (fun x : FreeMonoid α ↦ x.toList.length) h
            rw [toList_length_prod_cons, toList_one, List.length_nil] at hlen; omega
          exact eq_one_of_toList_length_zero hv0 ▸ hL v (List.mem_cons_of_mem _ List.mem_cons_self)
        have huC : u ∈ Submonoid.closure (lallementSat R : Set (FreeMonoid α)) :=
          Submonoid.subset_closure (hL u List.mem_cons_self)
        have hvsC : (v :: vs).prod ∈ Submonoid.closure (lallementSat R : Set (FreeMonoid α)) :=
          prod_list_mem_closure_of_mem fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
        rcases hirr u (v :: vs).prod (by rw [← hLp, List.prod_cons]) huC hvsC with h | h
        · exact False.elim (hu1 h)
        · exact False.elim (hvs1 h)
    refine ⟨hwS, fun u huS hne ⟨tl, htl⟩ ↦ ?_⟩
    have hq_eq : u * ofList tl = w := FreeMonoid.ext (by simpa using htl)
    have hq1 : ofList tl ≠ 1 := fun h ↦ hne (by simpa [h] using hq_eq)
    have hu1 : u ≠ 1 := fun h ↦ h1S (h ▸ huS)
    have huC : u ∈ Submonoid.closure (lallementSat R : Set (FreeMonoid α)) :=
      Submonoid.subset_closure huS
    have hwC' : u * ofList tl ∈ Submonoid.closure (lallementSat R : Set (FreeMonoid α)) :=
      hq_eq.symm ▸ hwC
    have hqC : ofList tl ∈ Submonoid.closure (lallementSat R : Set (FreeMonoid α)) :=
      (hA 1 u (ofList tl) (by simpa using huC) hwC').2.2
    rcases hirr u (ofList tl) hq_eq.symm huC hqC with h | h
    · exact hu1 h
    · exact hq1 h

end LallementAlgorithm
end FreeMonoid

/-! ### 3. Unconditional Base Cases and Multi-Relator Sharpness -/

namespace SpecialMonoid

section BaseCasesAndSharpness

/-- Unconditional Makanin base case under standard Lean axioms: for `R = {1}`,
`relatorMinimalPieces {1} = ∅`, so `MakaninGroup {1}` and `(SpecialMonoid {1})ˣ` are both trivial,
and `makaninGroupHom {1}` is bijective. -/
theorem makaninGroupHom_singleton_one_bijective (α : Type u) :
    Function.Bijective (makaninGroupHom ({(1 : FreeMonoid α)} : Set (FreeMonoid α))) := by
  let R : Set (FreeMonoid α) := {1}
  have hmin : relatorMinimalPieces R = ∅ := by
    ext u
    simp only [mem_relatorMinimalPieces_iff, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro r hr hu
    rw [Set.mem_singleton_iff] at hr; subst hr
    rw [FreeMonoid.minInvertiblePieces_one] at hu
    cases hu
  have hempty : IsEmpty (UnitPieceClass R) := by
    refine ⟨fun q ↦ Quotient.inductionOn q fun u ↦ ?_⟩
    rw [hmin] at u
    exact u.property
  have hsub : Subsingleton (MakaninGroup R) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨wx, rfl⟩ := PresentedGroup.mk_surjective _ x
    obtain ⟨wy, rfl⟩ := PresentedGroup.mk_surjective _ y
    have hw : ∀ w : FreeGroup (UnitPieceClass R), w = 1 := fun w ↦ by
      induction w using FreeGroup.induction_on with
      | one => rfl
      | of a => exact False.elim (hempty.false a)
      | inv_of a => exact False.elim (hempty.false a)
      | mul a b iha ihb => rw [iha, ihb, mul_one]
    rw [hw wx, hw wy]
  exact ⟨fun x y _ ↦ Subsingleton.elim x y, surjective_makaninGroupHom R⟩

/-- Unconditional overlap-free one-relator base case under standard Lean axioms: when `r ≠ 1` and
`{r}` is overlap-free, Lallement's computable code `FreeMonoid.lallementCode [r]` equals `{r}`. -/
theorem lallementCode_singleton_of_isOverlapFree {α : Type u} [DecidableEq α] {r : FreeMonoid α}
    (hr : r ≠ 1) (hof : FreeMonoid.IsOverlapFree ({r} : Set (FreeMonoid α))) :
    (FreeMonoid.lallementCode [r] : Set (FreeMonoid α)) = {r} := by
  have hset : {x : FreeMonoid α | x ∈ ([r] : List (FreeMonoid α))} = {r} := by
    ext x; simp
  rw [FreeMonoid.lallementCode_eq_adjanCode [r], hset]
  exact adjanCode_singleton_of_isOverlapFree hr hof

/-- Sharpness of the one-relator hypothesis in Adjan's theorem (proved under standard Lean axioms):
on the three-relator special monoid `adjanCounterexampleRels = {ab, cabd, cdd}`, `adjanCode` and
`lallementCode` strictly differ from `relatorMinimalPieces` (containing `cdd`, which is not a
minimal invertible piece since `c = 1` in the monoid). -/
theorem adjan_fails_multiRelator :
    FreeMonoid.adjanCode adjanCounterexampleRels ≠ relatorMinimalPieces adjanCounterexampleRels ∧
      (FreeMonoid.lallementCode
          [FreeMonoid.of (0 : Fin 4) * FreeMonoid.of 1,
           FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 3,
           FreeMonoid.of 2 * FreeMonoid.of 3 * FreeMonoid.of 3] :
        Set (FreeMonoid (Fin 4))) ≠ relatorMinimalPieces adjanCounterexampleRels := by
  have hcdd_in_adjan : FreeMonoid.of (2 : Fin 4) * FreeMonoid.of 3 * FreeMonoid.of 3 ∈
      FreeMonoid.adjanCode adjanCounterexampleRels := by
    rw [adjanCounterexample_adjanCode_eq, adjanCounterexampleRels_def]
    exact Or.inr (Or.inr rfl)
  have hcdd_not_min : FreeMonoid.of (2 : Fin 4) * FreeMonoid.of 3 * FreeMonoid.of 3 ∉
      relatorMinimalPieces adjanCounterexampleRels := by
    rintro ⟨r, hr, hu⟩
    exact adjanCounterexample_not_isMinimalInvertible_cdd
      (FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces _ hu)
  refine ⟨fun h ↦ hcdd_not_min (h ▸ hcdd_in_adjan), ?_⟩
  have hlist : {x : FreeMonoid (Fin 4) | x ∈
      ([FreeMonoid.of (0 : Fin 4) * FreeMonoid.of 1,
        FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 3,
        FreeMonoid.of 2 * FreeMonoid.of 3 * FreeMonoid.of 3] : List (FreeMonoid (Fin 4)))} =
      adjanCounterexampleRels := by
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      adjanCounterexampleRels_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [FreeMonoid.lallementCode_eq_adjanCode, hlist]
  exact fun h ↦ hcdd_not_min (h ▸ hcdd_in_adjan)

end BaseCasesAndSharpness

end SpecialMonoid

end

module

public import PaperLib.Algebra.KTheory.Determinant.Morita
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Indexed, Unstable, and Stable Steinberg Groups

For an associative unital ring `R` and an index type `I`, the indexed Steinberg group `St_I(R)`
(`PaperLib.Algebra.KTheory.IndexedSteinbergGroup I R`) is presented by elementary Steinberg
generators `x_{ij}(r)`
for distinct indices `i ≠ j` in `I` and elements `r : R`, subject to the Steinberg relations:

* **(S1)** `x_{ij}(r) * x_{ij}(s) = x_{ij}(r + s)`;
* **(S2)** `⁅x_{ij}(r), x_{kl}(s)⁆ = 1` when `j ≠ k` and `i ≠ l`;
* **(S3)** `⁅x_{ij}(r), x_{jk}(s)⁆ = x_{ik}(r * s)` for pairwise distinct `i, j, k`.

Specializing `I` to `Fin n` and `ℕ` gives the unstable Steinberg groups
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R` and the stable Steinberg group
`PaperLib.Algebra.KTheory.SteinbergGroup R`,
identified canonically with the direct limit `lim_n St_n(R)`. Sending `x_{ij}(r)` to the stabilized
elementary transvection `e_{ij}(r)` defines `PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R`
onto the stable
elementary subgroup `E(R)`. We establish perfection of `St_I(R)` (`|I| ≥ 3`), `St_n(R)` (`n ≥ 3`),
`St(R)`, and `E(R)`, nontriviality of `St(R)` over nontrivial rings, and naturality of `toStableGL`
under ring homomorphisms.

## Main declarations

* `PaperLib.Algebra.KTheory.IndexedSteinbergGen`, `PaperLib.Algebra.KTheory.stRelSet`: generator
  carrier
  and
  relators (S1)–(S3).
* `PaperLib.Algebra.KTheory.IndexedSteinbergGroup`,
  `PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen`,
  `PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift`,
  `PaperLib.Algebra.KTheory.IndexedSteinbergGroup.genAddHom`,
  `PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutator_eq_top`,
  `PaperLib.Algebra.KTheory.IndexedSteinbergGroup.isPerfect`,
  `PaperLib.Algebra.KTheory.IndexedSteinbergGroup.mapNonUnital`,
  `PaperLib.Algebra.KTheory.IndexedSteinbergGroup.mapIndex`: the
  `I`-indexed Steinberg group, its universal property, perfection, and functoriality.
* `PaperLib.Algebra.KTheory.UnstableSteinbergGroup`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize`,
  `PaperLib.Algebra.KTheory.UnstableSteinbergGroup.instDirectedSystem`: unstable Steinberg groups
  `St_n(R)` and
  stabilization directed system.
* `PaperLib.Algebra.KTheory.SteinbergGroup`, `PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.toDirectLimit`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv`: the stable
  Steinberg group `St(R)` and its direct-limit identification `lim_n St_n(R) ≃* St(R)`.
* `PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.isPerfect_elementarySubgroup`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.instNontrivial`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.map`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_comp_map`: canonical
  homomorphism to `GL(R)` with image `E(R)`, nontriviality, and covariant functoriality.

## References

* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped commutatorElement
open TauCeti

namespace PaperLib.Algebra.KTheory

/-! ## Indexed Steinberg groups -/

/-- Carrier of elementary generator labels `(row, col, ne, val)` with `row ≠ col` in `I` and
`val : R` for the Steinberg group `St_I(R)`. -/
structure IndexedSteinbergGen (I : Type*) (R : Type*) where
  /-- Row index of the elementary Steinberg generator. -/
  {row : I}
  /-- Column index of the elementary Steinberg generator. -/
  {col : I}
  /-- Off-diagonal witness `row ≠ col`. -/
  ne : row ≠ col
  /-- Ring parameter of the elementary Steinberg generator. -/
  val : R

/-- Defining relator set of the Steinberg group `St_I(R)` in `FreeGroup (IndexedSteinbergGen I R)`,
consisting of additivity (S1), non-chaining commutativity (S2), and the Chevalley commutator
relation (S3). -/
def stRelSet (I : Type*) (R : Type*) [Ring R] : Set (FreeGroup (IndexedSteinbergGen I R)) :=
  {w | ∃ (i j : I) (hij : i ≠ j) (r s : R), FreeGroup.of (IndexedSteinbergGen.mk hij r) *
    FreeGroup.of (IndexedSteinbergGen.mk hij s) * (FreeGroup.of (IndexedSteinbergGen.mk hij (r +
    s)))⁻¹ = w} ∪
  {w | ∃ (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l), j ≠ k ∧ i ≠ l ∧ ∃ (r s : R),
    ⁅FreeGroup.of (IndexedSteinbergGen.mk hij r), FreeGroup.of (IndexedSteinbergGen.mk hkl s)⁆ = w}
    ∪
  {w | ∃ (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R),
    ⁅FreeGroup.of (IndexedSteinbergGen.mk hij r), FreeGroup.of (IndexedSteinbergGen.mk hjk s)⁆ *
      (FreeGroup.of (IndexedSteinbergGen.mk hik (r * s)))⁻¹ = w}

/-- Explicit set description of `stRelSet`. -/
theorem stRelSet_def (I : Type*) (R : Type*) [Ring R] :
    stRelSet I R =
      {w | ∃ (i j : I) (hij : i ≠ j) (r s : R), FreeGroup.of (IndexedSteinbergGen.mk hij r) *
        FreeGroup.of (IndexedSteinbergGen.mk hij s) * (FreeGroup.of (IndexedSteinbergGen.mk hij (r
        + s)))⁻¹ = w} ∪
      {w | ∃ (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l), j ≠ k ∧ i ≠ l ∧ ∃ (r s : R),
        ⁅FreeGroup.of (IndexedSteinbergGen.mk hij r), FreeGroup.of (IndexedSteinbergGen.mk hkl s)⁆
        = w} ∪
      {w | ∃ (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R),
        ⁅FreeGroup.of (IndexedSteinbergGen.mk hij r), FreeGroup.of (IndexedSteinbergGen.mk hjk s)⁆ *
          (FreeGroup.of (IndexedSteinbergGen.mk hik (r * s)))⁻¹ = w} := (rfl)

/-- The Steinberg group `St_I(R)` indexed by `I` over an associative unital ring `R`, defined as
the group presented by `IndexedSteinbergGen I R` modulo `stRelSet I R`. -/
abbrev IndexedSteinbergGroup (I : Type*) (R : Type*) [Ring R] : Type _ :=
  PresentedGroup (stRelSet I R)
namespace IndexedSteinbergGroup
section Basic
variable {I R : Type*} [Ring R]

private lemma mk_freeGroup_of (a : IndexedSteinbergGen I R) :
    PresentedGroup.mk (stRelSet I R) (FreeGroup.of a) =
      PresentedGroup.of (rels := stRelSet I R) a := rfl

/-- The elementary Steinberg generator `x_{ij}(r)` in `IndexedSteinbergGroup I R` for distinct
indices `i ≠ j` and ring element `r : R`. -/
def gen {i j : I} (hij : i ≠ j) (r : R) : IndexedSteinbergGroup I R :=
  PresentedGroup.of (rels := stRelSet I R) (IndexedSteinbergGen.mk hij r)

/-- Explicit presentation-generator formula for `IndexedSteinbergGroup.gen`. -/
theorem gen_def {i j : I} (hij : i ≠ j) (r : R) :
    gen hij r = PresentedGroup.of (rels := stRelSet I R) (IndexedSteinbergGen.mk hij r) := (rfl)

/-- `IndexedSteinbergGroup.gen` depends on the indices `i, j` only up to equality. -/
theorem gen_congr {i i' j j' : I} (hi : i = i') (hj : j = j') (hij : i ≠ j) (hi'j' : i' ≠ j')
    (r : R) : gen hij r = gen hi'j' r := by subst hi; subst hj; rfl

/-- Two monoid homomorphisms out of `IndexedSteinbergGroup I R` are equal if they agree on every
elementary generator `gen hij r`. -/
@[ext] theorem hom_ext {M : Type*} [Monoid M] {f g : IndexedSteinbergGroup I R →* M}
    (h : ∀ {i j : I} (hij : i ≠ j) (r : R), f (gen hij r) = g (gen hij r)) : f = g := by
  have hmk : f.toHomUnits.comp (PresentedGroup.mk (stRelSet I R)) =
      g.toHomUnits.comp (PresentedGroup.mk (stRelSet I R)) :=
    FreeGroup.ext_hom _ _ fun a ↦ Units.ext (h a.ne a.val)
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact congrArg Units.val (DFunLike.congr_fun hmk w)

/-- Universal property of `IndexedSteinbergGroup I R`: any family `x` of elements in a group `G`
satisfying the Steinberg relations (S1)–(S3) extends uniquely to a group homomorphism
`IndexedSteinbergGroup I R →* G`. -/
def lift {G : Type*} [Group G] (x : ∀ {i j : I}, i ≠ j → R → G)
    (h_add : ∀ {i j : I} (hij : i ≠ j) (r s : R), x hij r * x hij s = x hij (r + s))
    (h_comm : ∀ {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → ∀ (r s : R), Commute (x hij r) (x hkl s))
    (h_chevalley : ∀ {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R),
      ⁅x hij r, x hjk s⁆ = x hik (r * s)) : IndexedSteinbergGroup I R →* G :=
  PresentedGroup.toGroup (f := fun a : IndexedSteinbergGen I R ↦ x a.ne a.val) <| by
    intro w hw; rw [stRelSet_def] at hw
    rcases hw with (⟨i, j, hij, r, s, rfl⟩ | ⟨i, j, k, l, hij, hkl, hjk, hil, r, s, rfl⟩) |
      ⟨i, j, k, hij, hjk, hik, r, s, rfl⟩
    · simp [h_add hij r s]
    · simpa using commutatorElement_eq_one_iff_commute.mpr (h_comm hij hkl hjk hil r s)
    · simp [h_chevalley hij hjk hik r s]

/-- Explicit characterization of `IndexedSteinbergGroup.lift` on elementary generators. -/
@[simp] theorem lift_gen {G : Type*} [Group G] {x : ∀ {i j : I}, i ≠ j → R → G}
    {h_add : ∀ {i j : I} (hij : i ≠ j) (r s : R), x hij r * x hij s = x hij (r + s)}
    {h_comm : ∀ {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → ∀ (r s : R), Commute (x hij r) (x hkl s)}
    {h_chevalley : ∀ {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R),
      ⁅x hij r, x hjk s⁆ = x hik (r * s)}
    {i j : I} (hij : i ≠ j) (r : R) :
    lift x h_add h_comm h_chevalley (gen hij r) = x hij r :=
  PresentedGroup.toGroup.of _

/-- Steinberg relation **(S1)**: `gen hij r * gen hij s = gen hij (r + s)`. -/
@[simp] theorem gen_mul_gen {i j : I} (hij : i ≠ j) (r s : R) :
    gen hij r * gen hij s = gen hij (r + s) := by
  have hrel : FreeGroup.of (IndexedSteinbergGen.mk hij r) * FreeGroup.of (IndexedSteinbergGen.mk
  hij s) *
      (FreeGroup.of (IndexedSteinbergGen.mk hij (r + s)))⁻¹ ∈ stRelSet I R := by
    rw [stRelSet_def]; exact Or.inl (Or.inl ⟨i, j, hij, r, s, rfl⟩)
  exact mul_inv_eq_one.mp <| by
    simpa only [map_mul, map_inv, mk_freeGroup_of, gen_def] using PresentedGroup.one_of_mem hrel

/-- Steinberg relation **(S2)** in commutator form: `⁅gen hij r, gen hkl s⁆ = 1` when `j ≠ k` and
`i ≠ l`. -/
theorem commutatorElement_gen_of_ne {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hil : i ≠ l) (r s : R) : ⁅gen hij r, gen hkl s⁆ = 1 := by
  have hrel : ⁅FreeGroup.of (IndexedSteinbergGen.mk hij r), FreeGroup.of (IndexedSteinbergGen.mk
  hkl s)⁆ ∈
      stRelSet I R := by
    rw [stRelSet_def]; exact Or.inl (Or.inr ⟨i, j, k, l, hij, hkl, hjk, hil, r, s, rfl⟩)
  simpa only [map_commutatorElement, mk_freeGroup_of, gen_def] using PresentedGroup.one_of_mem hrel

/-- Steinberg relation **(S2)**: `gen hij r` and `gen hkl s` commute when `j ≠ k` and `i ≠ l`. -/
theorem commute_gen {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l)
    (r s : R) : Commute (gen hij r) (gen hkl s) :=
  commutatorElement_eq_one_iff_commute.mp (commutatorElement_gen_of_ne hij hkl hjk hil r s)

/-- Steinberg relation **(S3)** (type-`A` Chevalley commutator formula):
`⁅gen hij r, gen hjk s⁆ = gen hik (r * s)` for pairwise distinct `i, j, k`. -/
theorem commutatorElement_gen {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    ⁅gen hij r, gen hjk s⁆ = gen hik (r * s) := by
  have hrel : ⁅FreeGroup.of (IndexedSteinbergGen.mk hij r), FreeGroup.of (IndexedSteinbergGen.mk
  hjk s)⁆ *
      (FreeGroup.of (IndexedSteinbergGen.mk hik (r * s)))⁻¹ ∈ stRelSet I R := by
    rw [stRelSet_def]; exact Or.inr ⟨i, j, k, hij, hjk, hik, r, s, rfl⟩
  exact mul_inv_eq_one.mp <| by
    simpa only [map_mul, map_inv, map_commutatorElement, mk_freeGroup_of, gen_def] using
      PresentedGroup.one_of_mem hrel

/-- In `IndexedSteinbergGroup I R`, parameter `0` gives the identity: `gen hij 0 = 1`. -/
@[simp] theorem gen_zero {i j : I} (hij : i ≠ j) : gen hij (0 : R) = 1 := by
  have hidem : gen hij (0 : R) * gen hij 0 = gen hij 0 * 1 := by
    rw [gen_mul_gen, add_zero, mul_one]
  exact mul_left_cancel hidem

/-- In `IndexedSteinbergGroup I R`, inverting `gen hij r` negates its parameter:
`(gen hij r)⁻¹ = gen hij (-r)`. -/
@[simp] theorem gen_inv {i j : I} (hij : i ≠ j) (r : R) : (gen hij r)⁻¹ = gen hij (-r) :=
  inv_eq_of_mul_eq_one_right (by rw [gen_mul_gen, add_neg_cancel, gen_zero])

/-- One-parameter root homomorphism `Multiplicative R →* IndexedSteinbergGroup I R` sending `r` to
`gen hij r.toAdd`. -/
def genAddHom {i j : I} (hij : i ≠ j) : Multiplicative R →* IndexedSteinbergGroup I R where
  toFun r := gen hij r.toAdd
  map_one' := gen_zero hij
  map_mul' r s := (gen_mul_gen hij r.toAdd s.toAdd).symm

/-- Evaluation of `genAddHom` on an element of `Multiplicative R`. -/
@[simp] theorem genAddHom_apply {i j : I} (hij : i ≠ j) (r : Multiplicative R) :
    genAddHom hij r = gen hij r.toAdd := (rfl)

/-- `IndexedSteinbergGroup I R` is generated as a group by its elementary Steinberg generators. -/
theorem closure_range_gen :
    Subgroup.closure {x : IndexedSteinbergGroup I R |
      ∃ (i j : I) (hij : i ≠ j) (r : R), gen hij r = x} = ⊤ := by
  let S : Subgroup (IndexedSteinbergGroup I R) :=
    Subgroup.closure {x | ∃ (i j : I) (hij : i ≠ j) (r : R), gen hij r = x}
  rw [eq_top_iff]; intro x _; obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
  refine @FreeGroup.induction_on _ (fun w ↦
    QuotientGroup.mk' (Subgroup.normalClosure (stRelSet I R)) w ∈ S) w S.one_mem ?_ ?_ ?_
  · exact fun a ↦ Subgroup.subset_closure ⟨a.row, a.col, a.ne, a.val, rfl⟩
  · exact fun a _ ↦ S.inv_mem (Subgroup.subset_closure ⟨a.row, a.col, a.ne, a.val, rfl⟩)
  · intro u v hu hv; rw [map_mul]; exact S.mul_mem hu hv

/-- Whenever `I` contains at least three pairwise distinct elements, `IndexedSteinbergGroup I R` is
equal to its own commutator subgroup. -/
theorem commutator_eq_top (hI : ∃ a b c : I, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    commutator (IndexedSteinbergGroup I R) = ⊤ := by
  classical
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hI
  rw [eq_top_iff, ← closure_range_gen, Subgroup.closure_le]
  rintro _ ⟨i, k, hik, r, rfl⟩
  have ⟨j, hij, hjk⟩ : ∃ j : I, i ≠ j ∧ j ≠ k := by
    by_cases hia : i = a
    · subst hia; exact if hkb : k = b then ⟨c, hac, hkb ▸ hbc.symm⟩ else ⟨b, hab, Ne.symm hkb⟩
    · by_cases hka : k = a
      · subst hka; exact if hib : i = b then ⟨c, hib ▸ hbc, hac.symm⟩ else ⟨b, hib, hab.symm⟩
      · exact ⟨a, hia, Ne.symm hka⟩
  rw [← mul_one r, ← commutatorElement_gen hij hjk hik r 1]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Whenever `I` contains at least three pairwise distinct elements, `IndexedSteinbergGroup I R` is
a perfect group. -/
theorem isPerfect (hI : ∃ a b c : I, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    Group.IsPerfect (IndexedSteinbergGroup I R) := ⟨commutator_eq_top hI⟩

/-- Over a subsingleton ring, `IndexedSteinbergGroup I R` is trivial. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (IndexedSteinbergGroup I R) := by
  refine ⟨fun x y ↦ ?_⟩
  have hbot : (⊤ : Subgroup (IndexedSteinbergGroup I R)) = ⊥ := by
    rw [← closure_range_gen, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨i, j, hij, r, rfl⟩; rw [Subsingleton.elim r 0, gen_zero]; rfl
  have hx : x ∈ (⊥ : Subgroup (IndexedSteinbergGroup I R)) := hbot ▸ Subgroup.mem_top x
  have hy : y ∈ (⊥ : Subgroup (IndexedSteinbergGroup I R)) := hbot ▸ Subgroup.mem_top y
  rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]
end Basic
section MapNonUnital
variable {I R S T : Type*} [Ring R] [Ring S] [Ring T]

/-- Group homomorphism `IndexedSteinbergGroup I R →* IndexedSteinbergGroup I S` induced by a
non-unital ring homomorphism `f : R →ₙ+* S`, sending `gen hij r` to `gen hij (f r)`. -/
def mapNonUnital (f : R →ₙ+* S) : IndexedSteinbergGroup I R →* IndexedSteinbergGroup I S :=
  lift (fun hij r ↦ gen hij (f r)) (fun hij r s ↦ by rw [gen_mul_gen, map_add])
    (fun hij hkl hjk hil r s ↦ commute_gen hij hkl hjk hil (f r) (f s))
    (fun hij hjk hik r s ↦ by rw [commutatorElement_gen hij hjk hik, map_mul])

/-- `mapNonUnital f` maps `gen hij r` to `gen hij (f r)`. -/
@[simp] theorem mapNonUnital_gen (f : R →ₙ+* S) {i j : I} (hij : i ≠ j) (r : R) :
    mapNonUnital f (gen hij r) = gen hij (f r) := by
  rw [mapNonUnital, lift, gen]; exact PresentedGroup.toGroup.of _

/-- `mapNonUnital` sends the identity non-unital ring homomorphism to the identity. -/
@[simp] theorem mapNonUnital_id :
    mapNonUnital (NonUnitalRingHom.id R) = MonoidHom.id (IndexedSteinbergGroup I R) := by
  ext i j hij r; simp

/-- `mapNonUnital` respects composition of non-unital ring homomorphisms. -/
theorem mapNonUnital_comp (f : R →ₙ+* S) (g : S →ₙ+* T) :
    mapNonUnital (g.comp f) = (mapNonUnital (I := I) g).comp (mapNonUnital (I := I) f) := by
  ext i j hij r; simp

/-- Functoriality along an injective index map `e : I → J` on `IndexedSteinbergGroup`. -/
def mapIndex {J : Type*} {e : I → J} (he : Function.Injective e) :
    IndexedSteinbergGroup I R →* IndexedSteinbergGroup J R :=
  lift (fun hij r ↦ gen (he.ne hij) r) (fun hij r s ↦ gen_mul_gen (he.ne hij) r s)
    (fun hij hkl hjk hil r s ↦ commute_gen (he.ne hij) (he.ne hkl) (he.ne hjk) (he.ne hil) r s)
    (fun hij hjk hik r s ↦ commutatorElement_gen (he.ne hij) (he.ne hjk) (he.ne hik) r s)

/-- `mapIndex he` sends `gen hij r` to `gen (he.ne hij) r`. -/
@[simp]
theorem mapIndex_gen {J : Type*} {e : I → J} (he : Function.Injective e) {i j : I} (hij : i ≠ j)
    (r : R) : mapIndex he (gen hij r) = gen (he.ne hij) r := by
  rw [mapIndex, lift, gen]; exact PresentedGroup.toGroup.of _
end MapNonUnital
end IndexedSteinbergGroup

/-! ## Unstable Steinberg groups and stabilization -/

/-- The unstable Steinberg group `St_n(R) = St_{Fin n}(R)` of size `n` over `R`. -/
abbrev UnstableSteinbergGroup (n : ℕ) (R : Type*) [Ring R] : Type _ :=
  IndexedSteinbergGroup (Fin n) R
namespace UnstableSteinbergGroup
section Stabilize
variable {R : Type*} [Ring R]

/-- Stabilization homomorphism `St_m(R) →* St_n(R)` (`m ≤ n`) induced by `Fin.castLE h`. -/
def stabilize {m n : ℕ} (h : m ≤ n) :
    UnstableSteinbergGroup m R →* UnstableSteinbergGroup n R :=
  IndexedSteinbergGroup.mapIndex (Fin.castLE_injective h)

/-- `stabilize h` preserves elementary generators along `Fin.castLE h`. -/
@[simp] theorem stabilize_gen {m n : ℕ} (h : m ≤ n) {i j : Fin m} (hij : i ≠ j) (r : R) :
    stabilize h (IndexedSteinbergGroup.gen hij r) =
      IndexedSteinbergGroup.gen ((Fin.castLE_injective h).ne hij) r :=
  IndexedSteinbergGroup.mapIndex_gen (Fin.castLE_injective h) hij r

/-- Stabilizing `UnstableSteinbergGroup n R` to the same size `n` is the identity. -/
@[simp] theorem stabilize_refl (n : ℕ) :
    stabilize (le_refl n) = MonoidHom.id (UnstableSteinbergGroup n R) := by
  ext i j hij r; simp only [stabilize_gen, MonoidHom.id_apply, Fin.castLE_refl]

/-- Stabilizations of unstable Steinberg groups compose functorially. -/
@[simp] theorem stabilize_stabilize {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (x : UnstableSteinbergGroup k R) :
    stabilize hmn (stabilize hkm x) = stabilize (hkm.trans hmn) x := by
  suffices hcomp : (stabilize hmn).comp (stabilize (R := R) hkm) = stabilize (hkm.trans hmn) from
    DFunLike.congr_fun hcomp x
  ext i j hij r; simp only [MonoidHom.comp_apply, stabilize_gen, Fin.castLE_castLE]
end Stabilize

/-- The unstable Steinberg groups `St_n(R)` and transition maps `stabilize` form a directed system
indexed by `ℕ`. -/
instance instDirectedSystem (R : Type*) [Ring R] :
    DirectedSystem (fun n : ℕ ↦ UnstableSteinbergGroup n R)
      (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) where
  map_self x := by simp
  map_map _ _ _ hij hjk x := stabilize_stabilize hij hjk x

/-- For `3 ≤ n`, the unstable Steinberg group `St_n(R)` equals its own commutator subgroup. -/
theorem commutator_eq_top {n : ℕ} (R : Type*) [Ring R] (hn : 3 ≤ n) :
    commutator (UnstableSteinbergGroup n R) = ⊤ := by
  refine IndexedSteinbergGroup.commutator_eq_top
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff]

/-- For `3 ≤ n`, the unstable Steinberg group `St_n(R)` is perfect. -/
theorem isPerfect {n : ℕ} (R : Type*) [Ring R] (hn : 3 ≤ n) :
    Group.IsPerfect (UnstableSteinbergGroup n R) := ⟨commutator_eq_top R hn⟩
end UnstableSteinbergGroup

/-! ## The stable Steinberg group, colimit presentation, and map to `GL(R)` -/

/-- The stable Steinberg group `St(R) = St_ℕ(R)` over an associative unital ring `R`. -/
abbrev SteinbergGroup (R : Type*) [Ring R] : Type _ := IndexedSteinbergGroup ℕ R
namespace SteinbergGroup

/-- The stable Steinberg group `St(R)` equals its own commutator subgroup. -/
theorem commutator_eq_top (R : Type*) [Ring R] : commutator (SteinbergGroup R) = ⊤ :=
  IndexedSteinbergGroup.commutator_eq_top ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- The stable Steinberg group `St(R)` is a perfect group for every ring `R`. -/
instance instIsPerfect (R : Type*) [Ring R] : Group.IsPerfect (SteinbergGroup R) :=
  ⟨commutator_eq_top R⟩
section DirectLimit
variable {R : Type*} [Ring R]

variable (R) in
/-- Canonical homomorphism `St_n(R) →* St(R)` induced by the inclusion `Fin n → ℕ`. -/
def ofUnstable (n : ℕ) : UnstableSteinbergGroup n R →* SteinbergGroup R :=
  IndexedSteinbergGroup.mapIndex (Fin.val_injective (n := n))

/-- `ofUnstable R n` sends an unstable generator `gen hij r` to `gen (i.val ≠ j.val) r`. -/
@[simp] theorem ofUnstable_gen (n : ℕ) {i j : Fin n} (hij : i ≠ j) (r : R) :
    ofUnstable R n (IndexedSteinbergGroup.gen hij r) =
      IndexedSteinbergGroup.gen (Fin.val_injective.ne hij) r :=
  IndexedSteinbergGroup.mapIndex_gen (Fin.val_injective (n := n)) hij r

/-- `ofUnstable` is compatible with stabilization `UnstableSteinbergGroup.stabilize`. -/
@[simp] theorem ofUnstable_stabilize {m n : ℕ} (h : m ≤ n) (x : UnstableSteinbergGroup m R) :
    ofUnstable R n (UnstableSteinbergGroup.stabilize h x) = ofUnstable R m x := by
  suffices hcomp : (ofUnstable R n).comp (UnstableSteinbergGroup.stabilize h) = ofUnstable R m from
    DFunLike.congr_fun hcomp x
  ext i j hij r
  simp only [MonoidHom.comp_apply, UnstableSteinbergGroup.stabilize_gen, ofUnstable_gen,
    Fin.val_castLE]

private lemma finMaxSucc_ne {i j : ℕ} (hij : i ≠ j) :
    (⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ : Fin (max i j + 1)) ≠
      ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ := Fin.ne_of_val_ne hij

private lemma directLimitOf_gen_eq {i j M : ℕ} (hiM : i < M) (hjM : j < M) (hij : i ≠ j) (r : R) :
    DirectLimit.Monoid.of (fun n : ℕ ↦ UnstableSteinbergGroup n R)
      (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) (max i j + 1)
      (IndexedSteinbergGroup.gen (finMaxSucc_ne hij) r) =
    DirectLimit.Monoid.of (fun n : ℕ ↦ UnstableSteinbergGroup n R)
      (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) M
      (IndexedSteinbergGroup.gen (Fin.ne_of_val_ne (i := ⟨i, hiM⟩) (j := ⟨j, hjM⟩) hij) r) := by
  have hNM : max i j + 1 ≤ M := by omega
  rw [← DirectLimit.Monoid.of_f hNM]
  exact congrArg _ (UnstableSteinbergGroup.stabilize_gen hNM _ r)

variable (R) in
/-- Inverse homomorphism `St(R) →* DirectLimit St_n(R)` sending `x_{ij}(r)` to its representative
in `St_{max i j + 1}(R)`. -/
def toDirectLimit : SteinbergGroup R →* DirectLimit (fun n : ℕ ↦ UnstableSteinbergGroup n R)
    (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) :=
  IndexedSteinbergGroup.lift
    (fun {i j} hij r ↦ DirectLimit.Monoid.of (fun n : ℕ ↦ UnstableSteinbergGroup n R)
      (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) (max i j + 1)
      (IndexedSteinbergGroup.gen
        (Fin.ne_of_val_ne (i := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩)
          (j := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩) hij) r))
    (fun hij r s ↦ by rw [← map_mul, IndexedSteinbergGroup.gen_mul_gen])
    (fun {i j k l} hij hkl hjk hil r s ↦ by
      let M := max (max i j) (max k l) + 1
      rw [directLimitOf_gen_eq (M := M) (by omega) (by omega) hij r,
        directLimitOf_gen_eq (M := M) (by omega) (by omega) hkl s]
      exact (IndexedSteinbergGroup.commute_gen _ _
        (Fin.ne_of_val_ne hjk) (Fin.ne_of_val_ne hil) r s).map _)
    (fun {i j k} hij hjk hik r s ↦ by
      let M := max (max i j) k + 1
      rw [directLimitOf_gen_eq (M := M) (by omega) (by omega) hij r,
        directLimitOf_gen_eq (M := M) (by omega) (by omega) hjk s,
        directLimitOf_gen_eq (M := M) (by omega) (by omega) hik (r * s), ← map_commutatorElement,
        IndexedSteinbergGroup.commutatorElement_gen])

/-- Evaluation of `toDirectLimit R` on a stable Steinberg generator `gen hij r`. -/
@[simp] theorem toDirectLimit_gen {i j : ℕ} (hij : i ≠ j) (r : R) :
    toDirectLimit R (IndexedSteinbergGroup.gen hij r) =
      DirectLimit.Monoid.of (fun n : ℕ ↦ UnstableSteinbergGroup n R)
        (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) (max i j + 1)
        (IndexedSteinbergGroup.gen
          (show (⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ : Fin (max i j + 1)) ≠
            ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ from Fin.ne_of_val_ne hij) r) := by
  rw [toDirectLimit, IndexedSteinbergGroup.lift, IndexedSteinbergGroup.gen]
  exact PresentedGroup.toGroup.of _

variable (R) in
/-- Canonical group isomorphism `lim_n St_n(R) ≃* St(R)` identifying the direct limit of unstable
Steinberg groups with the stable Steinberg group. -/
def directLimitEquiv :
    DirectLimit (fun n : ℕ ↦ UnstableSteinbergGroup n R)
      (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) ≃* SteinbergGroup R :=
  MonoidHom.toMulEquiv
    (DirectLimit.Monoid.lift (fun n : ℕ ↦ UnstableSteinbergGroup n R)
      (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) (ofUnstable R)
      fun _ _ h x ↦ ofUnstable_stabilize h x)
    (toDirectLimit R)
    (DirectLimit.Monoid.hom_ext fun n ↦ by
      ext i j hij r
      simp only [MonoidHom.comp_apply, DirectLimit.Monoid.lift_of, ofUnstable_gen,
        toDirectLimit_gen, MonoidHom.id_apply]
      rw [directLimitOf_gen_eq i.isLt j.isLt (Fin.val_injective.ne hij) r])
    (by
      ext i j hij r
      simp only [MonoidHom.comp_apply, toDirectLimit_gen, DirectLimit.Monoid.lift_of,
        ofUnstable_gen, MonoidHom.id_apply])

/-- `directLimitEquiv R` sends the class `⟦⟨n, x⟩⟧` to `ofUnstable R n x`. -/
@[simp] theorem directLimitEquiv_mk (n : ℕ) (x : UnstableSteinbergGroup n R) :
    directLimitEquiv R ⟦⟨n, x⟩⟧ = ofUnstable R n x := by simp [directLimitEquiv]

/-- `directLimitEquiv R` acts on component `n` as `ofUnstable R n`. -/
theorem directLimitEquiv_of (n : ℕ) (x : UnstableSteinbergGroup n R) :
    directLimitEquiv R
      (DirectLimit.Monoid.of (fun m : ℕ ↦ UnstableSteinbergGroup m R)
        (fun _ _ h ↦ UnstableSteinbergGroup.stabilize h) n x) =
      ofUnstable R n x := by simp

/-- The inverse of `directLimitEquiv R` is `toDirectLimit R`. -/
@[simp] theorem directLimitEquiv_symm_apply (x : SteinbergGroup R) :
    (directLimitEquiv R).symm x = toDirectLimit R x := by simp [directLimitEquiv]
end DirectLimit

/-! ## Canonical homomorphism `St(R) →* GL(R)` and functoriality -/
section ToStableGL
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

private lemma of_transvectionUnit_eq_of_lt {i j M : ℕ} (hiM : i < M) (hjM : j < M) (hij : i ≠ j)
    (r : R) :
    StableGeneralLinearGroup.of R (max i j + 1) (transvectionUnit (finMaxSucc_ne hij) r) =
    StableGeneralLinearGroup.of R M
      (transvectionUnit (Fin.ne_of_val_ne (i := ⟨i, hiM⟩) (j := ⟨j, hjM⟩) hij) r) := by
  have hNM : max i j + 1 ≤ M := by omega
  rw [← StableGeneralLinearGroup.of_stabilizeGL hNM, stabilizeGL_transvectionUnit]

variable (R) in
/-- Canonical group homomorphism `ϕ_R : St(R) →* GL(R)` sending each Steinberg generator `x_{ij}(r)`
to the stabilized elementary transvection `e_{ij}(r)` at matrix size `max i j + 1`. -/
def toStableGL : SteinbergGroup R →* StableGeneralLinearGroup R :=
  IndexedSteinbergGroup.lift
    (fun {i j} hij r ↦ StableGeneralLinearGroup.of R (max i j + 1)
      (transvectionUnit
        (Fin.ne_of_val_ne (i := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩)
          (j := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩) hij) r))
    (fun hij r s ↦ by rw [← map_mul, ← transvectionUnit_add])
    (fun {i j k l} hij hkl hjk hil r s ↦ by
      let M := max (max i j) (max k l) + 1
      rw [of_transvectionUnit_eq_of_lt (M := M) (by omega) (by omega) hij r,
        of_transvectionUnit_eq_of_lt (M := M) (by omega) (by omega) hkl s]
      exact (commute_transvectionUnit _ _ (Fin.ne_of_val_ne hjk) (Fin.ne_of_val_ne hil).symm
        r s).map _)
    (fun {i j k} hij hjk hik r s ↦ by
      let M := max (max i j) k + 1
      rw [of_transvectionUnit_eq_of_lt (M := M) (by omega) (by omega) hij r,
        of_transvectionUnit_eq_of_lt (M := M) (by omega) (by omega) hjk s,
        of_transvectionUnit_eq_of_lt (M := M) (by omega) (by omega) hik (r * s),
        ← map_commutatorElement, commutatorElement_transvectionUnit])

/-- Evaluation of `SteinbergGroup.toStableGL R` on `gen hij r` at its minimal stabilization size
`max i j + 1`. -/
@[simp] theorem toStableGL_gen {i j : ℕ} (hij : i ≠ j) (r : R) :
    toStableGL R (IndexedSteinbergGroup.gen hij r) =
      StableGeneralLinearGroup.of R (max i j + 1)
        (transvectionUnit
          (show (⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ : Fin (max i j + 1)) ≠
            ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ from Fin.ne_of_val_ne hij) r) := by
  rw [toStableGL, IndexedSteinbergGroup.lift, IndexedSteinbergGroup.gen]
  exact PresentedGroup.toGroup.of _

/-- Evaluation of `SteinbergGroup.toStableGL R` on `gen hij r` at any matrix size `M` exceeding
both `i` and `j`. -/
theorem toStableGL_gen_of_lt {i j M : ℕ} (hiM : i < M) (hjM : j < M) (hij : i ≠ j) (r : R) :
    toStableGL R (IndexedSteinbergGroup.gen hij r) =
      StableGeneralLinearGroup.of R M
        (transvectionUnit (show (⟨i, hiM⟩ : Fin M) ≠ ⟨j, hjM⟩ from Fin.ne_of_val_ne hij) r) :=
  (toStableGL_gen hij r).trans (of_transvectionUnit_eq_of_lt hiM hjM hij r)

variable (R) in
/-- The image of `SteinbergGroup.toStableGL R` is the stable elementary subgroup `E(R)`. -/
theorem range_toStableGL :
    (toStableGL R).range = StableGeneralLinearGroup.elementarySubgroup R := by
  refine le_antisymm ?_ ?_
  · rw [MonoidHom.range_eq_map, ← IndexedSteinbergGroup.closure_range_gen, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, j, hij, r, rfl⟩, rfl⟩
    rw [toStableGL_gen]
    exact StableGeneralLinearGroup.of_mem_elementarySubgroup
      (transvectionUnit_mem_elementarySubgroup _ _)
  · intro x hx
    obtain ⟨M, u, hu, rfl⟩ := StableGeneralLinearGroup.mem_elementarySubgroup_iff.mp hx
    have hle : (elementarySubgroup (Fin M) R).map (StableGeneralLinearGroup.of R M) ≤
        (toStableGL R).range := by
      refine Subgroup.map_le_iff_le_comap.mpr (elementarySubgroup_le_iff.mpr fun i j hij r ↦ ?_)
      exact ⟨IndexedSteinbergGroup.gen (Fin.val_injective.ne hij) r,
        toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) r⟩
    exact hle ⟨u, hu, rfl⟩

variable (R) in
/-- The stable elementary subgroup `E(R)` is a perfect group, being the homomorphic image of the
perfect group `St(R)`. -/
theorem isPerfect_elementarySubgroup :
    Group.IsPerfect (StableGeneralLinearGroup.elementarySubgroup R) := by
  let π : SteinbergGroup R →* StableGeneralLinearGroup.elementarySubgroup R :=
    (toStableGL R).codRestrict (StableGeneralLinearGroup.elementarySubgroup R) fun x ↦
      range_toStableGL R ▸ ⟨x, rfl⟩
  have hπ : Function.Surjective π := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := range_toStableGL R ▸ hy; exact ⟨x, rfl⟩
  have htop : (⊤ : Subgroup (SteinbergGroup R)).map π = ⊤ :=
    Subgroup.map_top_of_surjective π hπ
  refine ⟨?_⟩
  calc
    commutator (StableGeneralLinearGroup.elementarySubgroup R)
      = ⁅(⊤ : Subgroup (SteinbergGroup R)).map π, (⊤ : Subgroup (SteinbergGroup R)).map π⁆ := by
        rw [htop]; rfl
    _ = (commutator (SteinbergGroup R)).map π := (Subgroup.map_commutator ⊤ ⊤ π).symm
    _ = ⊤ := by rw [commutator_eq_top R, htop]

/-- Over any nontrivial ring `R`, the stable Steinberg group `St(R)` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SteinbergGroup R) := by
  refine ⟨⟨1, IndexedSteinbergGroup.gen Nat.zero_ne_one (1 : R), fun h ↦ ?_⟩⟩
  have hgl := congrArg (toStableGL R) h
  rw [map_one, toStableGL_gen_of_lt (M := 2) (by omega) (by omega)] at hgl
  have hunit : (1 : GL (Fin 2) R) =
      transvectionUnit (show (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ by decide) (1 : R) :=
    StableGeneralLinearGroup.of_injective 2 (by simpa only [map_one] using hgl)
  exact zero_ne_one <| transvectionUnit_injective
    (show (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ by decide)
    ((transvectionUnit_zero _).trans hunit)

/-- Covariant functoriality `St(f) : St(R) →* St(S)` induced by a unital ring homomorphism
`f : R →+* S`. -/
def map (f : R →+* S) : SteinbergGroup R →* SteinbergGroup S :=
  IndexedSteinbergGroup.mapNonUnital f.toNonUnitalRingHom

/-- Explicit unfolding of `SteinbergGroup.map` in terms of `IndexedSteinbergGroup.mapNonUnital`. -/
theorem map_def (f : R →+* S) :
    map f = IndexedSteinbergGroup.mapNonUnital f.toNonUnitalRingHom := (rfl)

/-- `SteinbergGroup.map f` sends `gen hij r` to `gen hij (f r)`. -/
@[simp] theorem map_gen (f : R →+* S) {i j : ℕ} (hij : i ≠ j) (r : R) :
    map f (IndexedSteinbergGroup.gen hij r) = IndexedSteinbergGroup.gen hij (f r) :=
  IndexedSteinbergGroup.mapNonUnital_gen f.toNonUnitalRingHom hij r

/-- `SteinbergGroup.map` sends the identity ring homomorphism to the identity group homomorphism. -/
@[simp] theorem map_id : map (RingHom.id R) = MonoidHom.id (SteinbergGroup R) :=
  IndexedSteinbergGroup.mapNonUnital_id

/-- `SteinbergGroup.map` respects composition of ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) :=
  IndexedSteinbergGroup.mapNonUnital_comp f.toNonUnitalRingHom g.toNonUnitalRingHom

/-- Applying `SteinbergGroup.map f` followed by `map g` agrees with `map (g.comp f)`. -/
@[simp] theorem map_map (f : R →+* S) (g : S →+* T) (x : SteinbergGroup R) :
    map g (map f x) = map (g.comp f) x := by rw [map_comp, MonoidHom.comp_apply]

/-- Naturality of `SteinbergGroup.toStableGL` with respect to ring homomorphisms `f : R →+* S`. -/
theorem toStableGL_comp_map (f : R →+* S) :
    (toStableGL S).comp (map f) =
      (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map f).comp (toStableGL R) := by
  ext i j hij r
  simp only [MonoidHom.comp_apply, map_gen, toStableGL_gen,
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
  refine congrArg _ (Units.ext (Matrix.ext fun p q ↦ ?_))
  simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply]

/-- Pointwise naturality of `SteinbergGroup.toStableGL` along `f : R →+* S`. -/
@[simp] theorem toStableGL_map (f : R →+* S) (x : SteinbergGroup R) :
    toStableGL S (map f x) =
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map f (toStableGL R x) :=
  DFunLike.congr_fun (toStableGL_comp_map f) x
end ToStableGL
end SteinbergGroup
end PaperLib.Algebra.KTheory

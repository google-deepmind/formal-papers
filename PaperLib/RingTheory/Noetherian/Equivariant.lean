module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.NoetherianSpace

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Equivariant Noetherian Rings and Spaces, Monomial Divisibility, and Colex Orders

This module develops foundational algebraic and topological equivariant Noetherianity alongside
Aschenbrenner--Hillar's monomial divisibility quasi-order and the colexicographic monomial order
on well-ordered variable sets:

1. **Group-stable ideals and equivariant Noetherian rings**: `PaperLib.Ideal.IsStable`,
   `PaperLib.Ideal.stableClosure`, lattice/homomorphism closure properties,
   `PaperLib.Ring.IsEquivariantlyNoetherian`, characterizations via absence of strictly ascending
   chains (`PaperLib.Ring.isEquivariantlyNoetherian_iff_not_exists_strictMono`), well-foundedness
   (`PaperLib.Ring.isEquivariantlyNoetherian_iff_wellFoundedGT`), and finite $G$-generation
   (`PaperLib.Ring.isEquivariantlyNoetherian_iff_forall_exists_finset`), permanence under
   Noetherian rings, equivariant surjections, and equivariant ring isomorphisms.
2. **Equivariantly Noetherian topological spaces**:
   `PaperLib.TopologicalSpace.IsEquivariantlyNoetherian`, open-set ACC characterization
   (`PaperLib.TopologicalSpace.isEquivariantlyNoetherian_iff_isOpen_monotone`), equivariant
   homeomorphism invariance, and descent from `NoetherianSpace`.
3. **Equivariant monomial divisibility and unit-twisted actions**:
   `PaperLib.MonomialOrder.equivariantDvd` as a preorder (`IsPreorder`) on `X →₀ ℕ`, unit-twisted
   monomial action and ideal-membership equivalence
   (`PaperLib.MonomialOrder.smul_monomial_one_exists_unit`,
   `PaperLib.MonomialOrder.monomial_one_mem_stableClosure_iff`), and the Aschenbrenner--Hillar
   non-Noetherianity criterion
   (`PaperLib.MonomialOrder.strictMono_stableClosure_of_not_equivariantDvd`,
   `PaperLib.MonomialOrder.not_isEquivariantlyNoetherian_of_not_wellQuasiOrdered`).
4. **Colexicographic monomial order and left-to-right lex failure**:
   `PaperLib.MonomialOrder.colex` on any well-ordered type `(X, LinearOrder, WellFoundedLT)` via
   order-dual transport, its largest-differing-coordinate characterization
   (`PaperLib.MonomialOrder.colex_lt_iff`), and non-well-foundedness of left-to-right lex on
   `ℕ →₀ ℕ` (`PaperLib.MonomialOrder.not_wellFoundedLT_lex_finsupp_nat`).
5. **Concrete nontrivial witnesses**: Noetherian descent
   (`PaperLib.Ring.isEquivariantlyNoetherian_of_isNoetherianRing`,
   `PaperLib.TopologicalSpace.isEquivariantlyNoetherian_of_noetherianSpace`) and failure of
   equivariant Noetherianity for `MvPolynomial ℕ ℚ` under the trivial group
   `Multiplicative (ULift Unit)`.

## Main declarations

- `PaperLib.Ideal.IsStable`, `PaperLib.Ideal.isStable_def`, `PaperLib.Ideal.isStable_bot`,
  `PaperLib.Ideal.isStable_top`, `PaperLib.Ideal.IsStable.sup`, `PaperLib.Ideal.IsStable.inf`,
  `PaperLib.Ideal.IsStable.iSup`, `PaperLib.Ideal.IsStable.iInf`, `PaperLib.Ideal.IsStable.comap`,
  `PaperLib.Ideal.IsStable.map`, `PaperLib.Ideal.stableClosure`,
  `PaperLib.Ideal.stableClosure_def`, `PaperLib.Ideal.isStable_stableClosure`,
  `PaperLib.Ideal.subset_stableClosure`, `PaperLib.Ideal.stableClosure_le_iff`
- `PaperLib.Ring.IsEquivariantlyNoetherian`, `PaperLib.Ring.isEquivariantlyNoetherian_def`,
  `PaperLib.Ring.isEquivariantlyNoetherian_iff_not_exists_strictMono`,
  `PaperLib.Ring.isEquivariantlyNoetherian_iff_wellFoundedGT`,
  `PaperLib.Ring.isEquivariantlyNoetherian_iff_forall_exists_finset`,
  `PaperLib.Ring.isEquivariantlyNoetherian_of_surjective`,
  `PaperLib.Ring.isEquivariantlyNoetherian_iff_of_equivariant`,
  `PaperLib.Ring.isEquivariantlyNoetherian_of_isNoetherianRing`
- `PaperLib.TopologicalSpace.IsEquivariantlyNoetherian`,
  `PaperLib.TopologicalSpace.isEquivariantlyNoetherian_def`,
  `PaperLib.TopologicalSpace.isEquivariantlyNoetherian_iff_isOpen_monotone`,
  `PaperLib.TopologicalSpace.isEquivariantlyNoetherian_iff_of_equivariant`,
  `PaperLib.TopologicalSpace.isEquivariantlyNoetherian_of_noetherianSpace`
- `PaperLib.MonomialOrder.equivariantDvd`, `PaperLib.MonomialOrder.equivariantDvd_def`,
  `PaperLib.MonomialOrder.equivariantDvd_iff`,
  `PaperLib.MonomialOrder.instIsPreorderEquivariantDvd`,
  `PaperLib.MonomialOrder.smul_monomial_one_exists_unit`,
  `PaperLib.MonomialOrder.smul_monomial_exists_unit`,
  `PaperLib.MonomialOrder.monomial_one_mem_stableClosure_iff`,
  `PaperLib.MonomialOrder.strictMono_stableClosure_of_not_equivariantDvd`,
  `PaperLib.MonomialOrder.not_isEquivariantlyNoetherian_of_not_equivariantDvd`,
  `PaperLib.MonomialOrder.not_isEquivariantlyNoetherian_of_not_wellQuasiOrdered`
- `PaperLib.MonomialOrder.colex`, `PaperLib.MonomialOrder.colex_lt_iff`,
  `PaperLib.MonomialOrder.colex_le_iff`, `PaperLib.MonomialOrder.colex_single_lt_iff`,
  `PaperLib.MonomialOrder.not_wellFoundedLT_lex_finsupp_nat`
- `PaperLib.Ring.trivialMulSemiringAction`,
  `PaperLib.Ring.not_isEquivariantlyNoetherian_multiplicative_ulift_unit`,
  `PaperLib.Ring.exists_mulSemiringAction_not_isEquivariantlyNoetherian_multiplicative_ulift_unit`

## References

- Matthias Aschenbrenner and Christopher J. Hillar, *Finite generation of symmetric ideals*,
  Transactions of the American Mathematical Society, 2007, `doi:10.1090/s0002-9947-07-04116-5`.
- Uwe Nagel and Tim Römer, *Equivariant Hilbert series in non-noetherian polynomial rings*,
  Journal of Algebra, 2017, `doi:10.1016/j.jalgebra.2017.05.011`.
* Shrawan Kumar, *Counter Example to a Strong Matroid Minor Conjecture*, arXiv:2412.04288 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Group-stable ideals and algebraic equivariant Noetherianity -/

namespace Ideal

section Stable

variable (G : Type*) [Group G] {R : Type*} [CommRing R] [MulSemiringAction G R]

/-- An ideal `I` of a commutative ring `R` with a `MulSemiringAction` of `G` is `G`-stable if
`g • x ∈ I` for every `g : G` and `x ∈ I`. -/
def IsStable (I : Ideal R) : Prop :=
  ∀ (g : G) ⦃x : R⦄, x ∈ I → g • x ∈ I

theorem isStable_def {I : Ideal R} :
    IsStable G I ↔ ∀ (g : G) ⦃x : R⦄, x ∈ I → g • x ∈ I :=
  Iff.rfl

@[simp]
theorem isStable_bot : IsStable G (⊥ : Ideal R) := by
  intro g x hx
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, smul_zero]

@[simp]
theorem isStable_top : IsStable G (⊤ : Ideal R) :=
  fun _ _ _ ↦ Submodule.mem_top

variable {G}

theorem IsStable.smul_mem {I : Ideal R} (hI : IsStable G I) (g : G) {x : R} (hx : x ∈ I) :
    g • x ∈ I :=
  hI g hx

theorem IsStable.smul_mem_iff {I : Ideal R} (hI : IsStable G I) (g : G) {x : R} :
    g • x ∈ I ↔ x ∈ I :=
  ⟨fun h ↦ by simpa [inv_smul_smul] using hI g⁻¹ h, fun h ↦ hI g h⟩

section Pointwise

open scoped Pointwise

theorem isStable_iff_forall_smul_le {I : Ideal R} :
    IsStable G I ↔ ∀ g : G, g • I ≤ I := by
  refine ⟨fun hI g x hx ↦ ?_, fun hI g x hx ↦ hI g (_root_.Ideal.smul_mem_pointwise_smul g x I hx)⟩
  rw [_root_.Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hx
  simpa [smul_inv_smul] using hI g hx

@[grind =]
theorem isStable_iff_forall_smul_eq {I : Ideal R} :
    IsStable G I ↔ ∀ g : G, g • I = I := by
  rw [isStable_iff_forall_smul_le]
  refine ⟨fun h g ↦ le_antisymm (h g) ?_, fun h g ↦ (h g).le⟩
  calc
    I = g • (g⁻¹ • I) := (smul_inv_smul g I).symm
    _ ≤ g • I := smul_mono_right g (h g⁻¹)

end Pointwise

@[simp]
theorem IsStable.sup {I J : Ideal R} (hI : IsStable G I) (hJ : IsStable G J) :
    IsStable G (I ⊔ J) := by
  intro g x hx
  rw [Submodule.mem_sup] at hx ⊢
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  exact ⟨g • y, hI g hy, g • z, hJ g hz, (smul_add g y z).symm⟩

@[simp]
theorem IsStable.inf {I J : Ideal R} (hI : IsStable G I) (hJ : IsStable G J) :
    IsStable G (I ⊓ J) :=
  fun g _ hx ↦ ⟨hI g hx.1, hJ g hx.2⟩

@[simp]
theorem IsStable.iSup {ι : Type*} {I : ι → Ideal R} (hI : ∀ i, IsStable G (I i)) :
    IsStable G (⨆ i, I i) := by
  intro g x hx
  rw [Submodule.iSup_eq_span] at hx ⊢
  refine Submodule.span_induction
    (p := fun y _ ↦ g • y ∈ _root_.Ideal.span (⋃ i, (I i : Set R))) ?_
    (by simp) (fun a b _ _ ha hb ↦ by simpa [smul_add] using add_mem ha hb)
    (fun r a _ ha ↦ by simpa [smul_eq_mul, smul_mul'] using _root_.Ideal.mul_mem_left _ (g • r) ha)
    hx
  intro y hy
  rcases Set.mem_iUnion.1 hy with ⟨i, hi⟩
  exact _root_.Ideal.subset_span (Set.mem_iUnion.2 ⟨i, hI i g hi⟩)

@[simp]
theorem IsStable.iInf {ι : Type*} {I : ι → Ideal R} (hI : ∀ i, IsStable G (I i)) :
    IsStable G (⨅ i, I i) := by
  intro g x hx
  rw [Submodule.mem_iInf] at hx ⊢
  exact fun i ↦ hI i g (hx i)

section Hom

variable {S : Type*} [CommRing S] [MulSemiringAction G S]

theorem IsStable.comap {f : R →+* S} (hf : ∀ (g : G) (x : R), f (g • x) = g • f x)
    {J : Ideal S} (hJ : IsStable G J) : IsStable G (J.comap f) := by
  intro g x hx
  rw [_root_.Ideal.mem_comap] at hx ⊢
  rw [hf]
  exact hJ g hx

theorem IsStable.map {f : R →+* S} (hf : ∀ (g : G) (x : R), f (g • x) = g • f x)
    {I : Ideal R} (hI : IsStable G I) : IsStable G (I.map f) := by
  intro g y hy
  rw [_root_.Ideal.map] at hy ⊢
  refine Submodule.span_induction (p := fun z _ ↦ g • z ∈ _root_.Ideal.span (f '' (I : Set R))) ?_
    (by simp) (fun a b _ _ ha hb ↦ by simpa [smul_add] using add_mem ha hb)
    (fun s a _ ha ↦ by simpa [smul_eq_mul, smul_mul'] using _root_.Ideal.mul_mem_left _ (g • s) ha)
    hy
  rintro _ ⟨x, hx, rfl⟩
  rw [← hf]
  exact _root_.Ideal.subset_span ⟨g • x, hI g hx, rfl⟩

@[simp, grind =]
theorem isStable_comap_iff_of_equivariant (e : R ≃+* S)
    (he : ∀ (g : G) (x : R), e (g • x) = g • e x) {J : Ideal S} :
    IsStable G (J.comap (e : R →+* S)) ↔ IsStable G J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap (f := (e : R →+* S)) he⟩
  have hmap : (J.comap (e : R →+* S)).map (e : R →+* S) = J :=
    _root_.Ideal.map_comap_of_surjective _ e.surjective J
  rw [← hmap]
  exact h.map (f := (e : R →+* S)) he

@[simp, grind =]
theorem isStable_map_iff_of_equivariant (e : R ≃+* S)
    (he : ∀ (g : G) (x : R), e (g • x) = g • e x) {I : Ideal R} :
    IsStable G (I.map (e : R →+* S)) ↔ IsStable G I := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (f := (e : R →+* S)) he⟩
  have hcomap : (I.map (e : R →+* S)).comap (e : R →+* S) = I :=
    _root_.Ideal.comap_map_of_bijective (f := (e : R →+* S)) e.bijective
  rw [← hcomap]
  exact h.comap (f := (e : R →+* S)) he

end Hom

variable (G)

/-- The `G`-stable closure of a subset `S ⊆ R`, i.e., the smallest `G`-stable ideal of `R`
containing `S`, defined as `Ideal.span (⋃ g : G, (g • ·) '' S)`. -/
def stableClosure (S : Set R) : Ideal R :=
  _root_.Ideal.span (⋃ g : G, (g • ·) '' S)

theorem stableClosure_def (S : Set R) :
    stableClosure G S = _root_.Ideal.span (⋃ g : G, (g • ·) '' S) := by
  rfl

@[simp]
theorem isStable_stableClosure (S : Set R) : IsStable G (stableClosure G S) := by
  intro g x hx
  rw [stableClosure_def] at hx ⊢
  refine Submodule.span_induction
    (p := fun z _ ↦ g • z ∈ _root_.Ideal.span (⋃ h : G, (h • ·) '' S)) ?_
    (by simp) (fun a b _ _ ha hb ↦ by simpa [smul_add] using add_mem ha hb)
    (fun r a _ ha ↦ by simpa [smul_eq_mul, smul_mul'] using _root_.Ideal.mul_mem_left _ (g • r) ha)
    hx
  intro y hy
  rcases Set.mem_iUnion.1 hy with ⟨h, z, hz, rfl⟩
  refine _root_.Ideal.subset_span (Set.mem_iUnion.2 ⟨g * h, z, hz, ?_⟩)
  dsimp only
  rw [mul_smul]

theorem subset_stableClosure (S : Set R) : S ⊆ (stableClosure G S : Set R) := by
  intro x hx
  refine _root_.Ideal.subset_span (Set.mem_iUnion.2 ⟨1, x, hx, one_smul G x⟩)

theorem mem_stableClosure_of_mem {S : Set R} {x : R} (hx : x ∈ S) :
    x ∈ stableClosure G S :=
  subset_stableClosure G S hx

theorem smul_mem_stableClosure {S : Set R} (g : G) {x : R} (hx : x ∈ S) :
    g • x ∈ stableClosure G S :=
  (isStable_stableClosure G S) g (mem_stableClosure_of_mem G hx)

theorem stableClosure_le_iff' {S : Set R} {I : Ideal R} :
    stableClosure G S ≤ I ↔ ∀ g : G, ∀ x ∈ S, g • x ∈ I := by
  rw [stableClosure_def, _root_.Ideal.span_le]
  constructor
  · intro h g x hx
    exact h (Set.mem_iUnion.2 ⟨g, x, hx, rfl⟩)
  · intro h y hy
    rcases Set.mem_iUnion.1 hy with ⟨g, x, hx, rfl⟩
    exact h g x hx

theorem stableClosure_le_iff {S : Set R} {I : Ideal R} (hI : IsStable G I) :
    stableClosure G S ≤ I ↔ S ⊆ (I : Set R) := by
  rw [stableClosure_le_iff']
  exact ⟨fun h x hx ↦ one_smul G x ▸ h 1 x hx, fun h g x hx ↦ hI g (h hx)⟩

theorem stableClosure_mono {S T : Set R} (hST : S ⊆ T) :
    stableClosure G S ≤ stableClosure G T :=
  (stableClosure_le_iff G (isStable_stableClosure G T)).2 (hST.trans (subset_stableClosure G T))

@[simp]
theorem stableClosure_empty : stableClosure G (∅ : Set R) = ⊥ := by
  simp [stableClosure_def]

theorem stableClosure_eq_of_isStable {I : Ideal R} (hI : IsStable G I) :
    stableClosure G (I : Set R) = I :=
  le_antisymm ((stableClosure_le_iff G hI).2 Set.Subset.rfl) (subset_stableClosure G (I : Set R))

theorem map_stableClosure {S : Type*} [CommRing S] [MulSemiringAction G S] {f : R →+* S}
    (hf : ∀ (g : G) (x : R), f (g • x) = g • f x) (T : Set R) :
    (stableClosure G T).map f = stableClosure G (f '' T) := by
  rw [stableClosure_def, stableClosure_def, _root_.Ideal.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩
    exact ⟨g, f x, ⟨x, hx, rfl⟩, (hf g x).symm⟩
  · rintro ⟨g, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨g • x, ⟨g, x, hx, rfl⟩, hf g x⟩

end Stable

end Ideal

/-! ### 2. Equivariantly Noetherian rings -/

namespace Ring

section EquivariantNoetherian

variable (G R : Type*) [Group G] [CommRing R] [MulSemiringAction G R]

/-- A commutative ring `R` equipped with a `MulSemiringAction` of `G` is `G`-equivariantly
Noetherian if every ascending chain of `G`-stable ideals stabilizes. -/
def IsEquivariantlyNoetherian : Prop :=
  ∀ I : ℕ →o Ideal R, (∀ n, Ideal.IsStable G (I n)) → ∃ N, ∀ n, N ≤ n → I n = I N

theorem isEquivariantlyNoetherian_def :
    IsEquivariantlyNoetherian G R ↔
      ∀ I : ℕ →o Ideal R, (∀ n, Ideal.IsStable G (I n)) → ∃ N, ∀ n, N ≤ n → I n = I N :=
  Iff.rfl

/-- Any ordinary Noetherian commutative ring is `G`-equivariantly Noetherian. -/
theorem isEquivariantlyNoetherian_of_isNoetherianRing [IsNoetherianRing R] :
    IsEquivariantlyNoetherian G R := by
  intro I _
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    (I : ℕ →o Submodule R R)
  exact ⟨N, fun n hn ↦ (hN n hn).symm⟩

variable {G R}

/-- A commutative ring is `G`-equivariantly Noetherian iff `WellFoundedGT` holds on the subtype
of `G`-stable ideals. -/
theorem isEquivariantlyNoetherian_iff_wellFoundedGT :
    IsEquivariantlyNoetherian G R ↔ WellFoundedGT {I : Ideal R // Ideal.IsStable G I} := by
  rw [isEquivariantlyNoetherian_def, wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · intro h f
    let f' : ℕ →o Ideal R := ⟨fun n ↦ (f n).val, fun _ _ hmn ↦ f.monotone hmn⟩
    obtain ⟨N, hN⟩ := h f' fun n ↦ (f n).property
    exact ⟨N, fun n hn ↦ Subtype.ext (hN n hn).symm⟩
  · intro h I hI
    let I' : ℕ →o {J : Ideal R // Ideal.IsStable G J} :=
      ⟨fun n ↦ ⟨I n, hI n⟩, fun _ _ hmn ↦ I.monotone hmn⟩
    obtain ⟨N, hN⟩ := h I'
    exact ⟨N, fun n hn ↦ congrArg Subtype.val (hN n hn).symm⟩

/-- A commutative ring is `G`-equivariantly Noetherian iff there is no strictly increasing
sequence of `G`-stable ideals. -/
theorem isEquivariantlyNoetherian_iff_not_exists_strictMono :
    IsEquivariantlyNoetherian G R ↔
      ¬ ∃ I : ℕ → Ideal R, StrictMono I ∧ ∀ n, Ideal.IsStable G (I n) := by
  rw [isEquivariantlyNoetherian_iff_wellFoundedGT, WellFoundedGT,
    RelEmbedding.wellFounded_iff_isEmpty]
  constructor
  · rintro ⟨hempty⟩ ⟨I, hI, hs⟩
    let f : ((· > ·) : ℕ → ℕ → Prop) ↪r ((· < ·) :
        OrderDual {J : Ideal R // Ideal.IsStable G J} →
          OrderDual {J : Ideal R // Ideal.IsStable G J} → Prop) :=
      { toFun := fun n ↦ OrderDual.toDual ⟨I n, hs n⟩
        inj' := fun a b hab ↦ hI.injective (congrArg Subtype.val (OrderDual.ofDual.injective hab))
        map_rel_iff' := by
          intro a b
          change (⟨I b, hs b⟩ : {J : Ideal R // Ideal.IsStable G J}) < ⟨I a, hs a⟩ ↔ a > b
          exact StrictMono.lt_iff_lt hI }
    exact hempty f
  · intro hno
    refine ⟨fun f ↦ hno ?_⟩
    refine ⟨fun n ↦ (OrderDual.ofDual (f n)).val, fun a b hab ↦ ?_,
      fun n ↦ (OrderDual.ofDual (f n)).property⟩
    exact f.map_rel_iff.2 hab

/-- A commutative ring is `G`-equivariantly Noetherian iff every `G`-stable ideal is generated
as a `G`-stable ideal by a finite subset. -/
theorem isEquivariantlyNoetherian_iff_forall_exists_finset :
    IsEquivariantlyNoetherian G R ↔
      ∀ I : Ideal R, Ideal.IsStable G I →
        ∃ s : Finset R, I = Ideal.stableClosure G (s : Set R) := by
  constructor
  · intro h I hI
    classical
    rw [isEquivariantlyNoetherian_iff_wellFoundedGT] at h
    let S : Set {J : Ideal R // Ideal.IsStable G J} :=
      {J | ∃ s : Finset R, J.val = Ideal.stableClosure G (s : Set R) ∧ J.val ≤ I}
    have hS : S.Nonempty := ⟨⟨⊥, Ideal.isStable_bot G⟩, ∅, by simp⟩
    obtain ⟨J₀, ⟨s₀, hs₀, hJ₀I⟩, hmax⟩ := h.has_min S hS
    refine ⟨s₀, ?_⟩
    rw [← hs₀]
    refine le_antisymm ?_ hJ₀I
    by_contra hnot
    obtain ⟨x, hxI, hxJ₀⟩ := Set.not_subset.1 hnot
    let J₁ : {J : Ideal R // Ideal.IsStable G J} :=
      ⟨Ideal.stableClosure G ((insert x s₀ : Finset R) : Set R), Ideal.isStable_stableClosure G _⟩
    have hJ₁_mem : J₁ ∈ S := by
      refine ⟨insert x s₀, rfl, (Ideal.stableClosure_le_iff G hI).2 ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | hys₀
      · exact hxI
      · exact hJ₀I (hs₀ ▸ Ideal.subset_stableClosure G (s₀ : Set R) hys₀)
    have hJ₀_lt_J₁ : J₀ < J₁ := by
      refine lt_of_le_of_ne ?_ ?_
      · change J₀.val ≤ J₁.val
        rw [hs₀]
        exact Ideal.stableClosure_mono G (by simp)
      · intro heq
        apply hxJ₀
        have hxJ₁ : x ∈ J₁.val := Ideal.mem_stableClosure_of_mem G (by simp)
        rwa [← heq] at hxJ₁
    exact hmax J₁ hJ₁_mem hJ₀_lt_J₁
  · intro hfg I hI
    let J : Ideal R := ⨆ n, I n
    have hJ : Ideal.IsStable G J := Ideal.IsStable.iSup hI
    obtain ⟨s, hs⟩ := hfg J hJ
    have hdir : Directed (· ≤ ·) I := I.monotone.directed_le
    have hex : ∀ x : R, x ∈ s → ∃ n, x ∈ I n := fun x hx ↦ by
      have hxJ : x ∈ J := by
        rw [hs]
        exact Ideal.mem_stableClosure_of_mem G hx
      exact (Submodule.mem_iSup_of_directed I hdir).1 hxJ
    classical
    choose idx hidx using hex
    let N : ℕ := s.attach.sup fun x ↦ idx x.val x.property
    refine ⟨N, fun n hn ↦ le_antisymm ?_ (I.monotone hn)⟩
    have hsIN : (s : Set R) ⊆ (I N : Set R) := by
      intro x hx
      have hle : idx x hx ≤ N :=
        Finset.le_sup (f := fun y : s ↦ idx y.val y.property) (Finset.mem_attach s ⟨x, hx⟩)
      exact I.monotone hle (hidx x hx)
    have hJIN : J ≤ I N := by
      rw [hs]
      exact (Ideal.stableClosure_le_iff G (hI N)).2 hsIN
    exact (le_iSup I n).trans hJIN

/-- Equivariant Noetherianity descends along surjective `G`-equivariant ring homomorphisms. -/
theorem isEquivariantlyNoetherian_of_surjective {S : Type*} [CommRing S] [MulSemiringAction G S]
    (f : R →+* S) (hf_surj : Function.Surjective f)
    (hf_smul : ∀ (g : G) (x : R), f (g • x) = g • f x)
    (hR : IsEquivariantlyNoetherian G R) : IsEquivariantlyNoetherian G S := by
  intro J hJ
  let I : ℕ →o Ideal R :=
    ⟨fun n ↦ (J n).comap f, fun _ _ hmn ↦ _root_.Ideal.comap_mono (J.monotone hmn)⟩
  obtain ⟨N, hN⟩ := hR I fun n ↦ (hJ n).comap hf_smul
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmap : ((J n).comap f).map f = ((J N).comap f).map f :=
    congrArg (_root_.Ideal.map f) (hN n hn)
  simpa [_root_.Ideal.map_comap_of_surjective f hf_surj] using hmap

/-- Equivariant Noetherianity is invariant under `G`-equivariant ring isomorphisms. -/
theorem isEquivariantlyNoetherian_iff_of_equivariant {S : Type*} [CommRing S]
    [MulSemiringAction G S] (e : R ≃+* S) (he : ∀ (g : G) (x : R), e (g • x) = g • e x) :
    IsEquivariantlyNoetherian G R ↔ IsEquivariantlyNoetherian G S := by
  refine ⟨isEquivariantlyNoetherian_of_surjective e.toRingHom e.surjective he, fun hS ↦ ?_⟩
  have he_symm : ∀ (g : G) (y : S), e.symm (g • y) = g • e.symm y := fun g y ↦
    e.injective (by simp [he])
  exact isEquivariantlyNoetherian_of_surjective e.symm.toRingHom e.symm.surjective he_symm hS

end EquivariantNoetherian

end Ring

/-! ### 3. Equivariantly Noetherian topological spaces -/

namespace TopologicalSpace

private lemma smul_image_compl_subset_compl {G X : Type*} [Group G] [MulAction G X] {Z : Set X}
    (hZ : ∀ g : G, (g • ·) '' Z ⊆ Z) : ∀ g : G, (g • ·) '' Zᶜ ⊆ Zᶜ := by
  rintro g _ ⟨x, hx, rfl⟩ hmem
  apply hx
  have hinv : g⁻¹ • (g • x) ∈ Z := hZ g⁻¹ ⟨g • x, hmem, rfl⟩
  simpa [inv_smul_smul] using hinv

private lemma isEquivariantlyNoetherian_of_homeomorph_aux {G A B : Type*} [Group G]
    [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B]
    (φ : A ≃ₜ B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    (∀ Z : ℕ → Set A, Antitone Z → (∀ n, IsClosed (Z n) ∧ ∀ g : G, (g • ·) '' Z n ⊆ Z n) →
      ∃ N, ∀ n, N ≤ n → Z n = Z N) →
    (∀ Z : ℕ → Set B, Antitone Z → (∀ n, IsClosed (Z n) ∧ ∀ g : G, (g • ·) '' Z n ⊆ Z n) →
      ∃ N, ∀ n, N ≤ n → Z n = Z N) := by
  intro hA Z hZanti hZ
  obtain ⟨N, hN⟩ := hA (fun n ↦ φ ⁻¹' Z n)
    (fun _ _ hmn ↦ Set.preimage_mono (hZanti hmn))
    fun n ↦ ⟨(hZ n).1.preimage φ.continuous, by
      rintro g _ ⟨a, ha, rfl⟩
      change φ (g • a) ∈ Z n
      rw [hφ]
      exact (hZ n).2 g ⟨φ a, ha, rfl⟩⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have him := congrArg (fun S ↦ φ '' S) (hN n hn)
  simpa [Set.image_preimage_eq _ φ.surjective] using him

section EquivariantSpace

variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]

/-- A topological space `X` with a group action of `G` is `G`-equivariantly Noetherian if every
descending sequence of closed `G`-stable subsets stabilizes. -/
def IsEquivariantlyNoetherian : Prop :=
  ∀ Z : ℕ → Set X, Antitone Z → (∀ n, IsClosed (Z n) ∧ ∀ g : G, (g • ·) '' Z n ⊆ Z n) →
    ∃ N, ∀ n, N ≤ n → Z n = Z N

theorem isEquivariantlyNoetherian_def :
    IsEquivariantlyNoetherian G X ↔
      ∀ Z : ℕ → Set X, Antitone Z → (∀ n, IsClosed (Z n) ∧ ∀ g : G, (g • ·) '' Z n ⊆ Z n) →
        ∃ N, ∀ n, N ≤ n → Z n = Z N :=
  Iff.rfl

/-- Any Noetherian topological space is `G`-equivariantly Noetherian for every group action. -/
theorem isEquivariantlyNoetherian_of_noetherianSpace [_root_.TopologicalSpace.NoetherianSpace X] :
    IsEquivariantlyNoetherian G X := by
  intro Z hZanti hZ
  let C : ℕ →o (_root_.TopologicalSpace.Closeds X)ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual ⟨Z n, (hZ n).1⟩, fun _ _ hmn ↦ hZanti hmn⟩
  have hwf : WellFoundedGT (_root_.TopologicalSpace.Closeds X)ᵒᵈ :=
    inferInstanceAs (WellFoundedLT (_root_.TopologicalSpace.Closeds X))
  obtain ⟨N, hN⟩ := wellFoundedGT_iff_monotone_chain_condition.1 hwf C
  refine ⟨N, fun n hn ↦ ?_⟩
  exact congrArg
    (fun c : (_root_.TopologicalSpace.Closeds X)ᵒᵈ ↦
      ((OrderDual.ofDual c : _root_.TopologicalSpace.Closeds X) : Set X))
    (hN n hn).symm

variable {G X}

/-- A topological space is `G`-equivariantly Noetherian iff every ascending sequence of open
`G`-stable subsets stabilizes. -/
theorem isEquivariantlyNoetherian_iff_isOpen_monotone :
    IsEquivariantlyNoetherian G X ↔
      ∀ U : ℕ →o Set X, (∀ n, IsOpen (U n) ∧ ∀ g : G, (g • ·) '' U n ⊆ U n) →
        ∃ N, ∀ n, N ≤ n → U n = U N := by
  constructor
  · intro h U hU
    obtain ⟨N, hN⟩ := h (fun n ↦ (U n)ᶜ)
      (fun _ _ hmn ↦ Set.compl_subset_compl.2 (U.monotone hmn))
      fun n ↦ ⟨(hU n).1.isClosed_compl, smul_image_compl_subset_compl (hU n).2⟩
    exact ⟨N, fun n hn ↦ compl_inj_iff.1 (hN n hn)⟩
  · intro h Z hZanti hZ
    let U : ℕ →o Set X :=
      ⟨fun n ↦ (Z n)ᶜ, fun _ _ hmn ↦ Set.compl_subset_compl.2 (hZanti hmn)⟩
    obtain ⟨N, hN⟩ := h U fun n ↦ ⟨(hZ n).1.isOpen_compl, smul_image_compl_subset_compl (hZ n).2⟩
    exact ⟨N, fun n hn ↦ compl_inj_iff.1 (hN n hn)⟩

/-- Equivariant Noetherianity of topological spaces is invariant under `G`-equivariant
homeomorphisms. -/
theorem isEquivariantlyNoetherian_iff_of_equivariant {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsEquivariantlyNoetherian G X ↔ IsEquivariantlyNoetherian G Y := by
  refine ⟨isEquivariantlyNoetherian_of_homeomorph_aux e he,
    isEquivariantlyNoetherian_of_homeomorph_aux e.symm (fun g y ↦ e.injective ?_)⟩
  simp [he]

end EquivariantSpace

end TopologicalSpace

/-! ### 4. Equivariant monomial divisibility and unit-twisted permutation actions -/

namespace MonomialOrder

section EquivariantDvd

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- The Aschenbrenner--Hillar equivariant monomial divisibility quasi-order `|_G` on `X →₀ ℕ`:
`m₁` equivariantly divides `m₂` iff there exist `g : G` and `z : X →₀ ℕ` such that
`Finsupp.equivMapDomain (MulAction.toPerm g) m₁ + z = m₂`. -/
def equivariantDvd (m₁ m₂ : X →₀ ℕ) : Prop :=
  ∃ (g : G) (z : X →₀ ℕ), Finsupp.equivMapDomain (MulAction.toPerm g) m₁ + z = m₂

theorem equivariantDvd_def {m₁ m₂ : X →₀ ℕ} :
    equivariantDvd G m₁ m₂ ↔
      ∃ (g : G) (z : X →₀ ℕ), Finsupp.equivMapDomain (MulAction.toPerm g) m₁ + z = m₂ :=
  Iff.rfl

theorem equivariantDvd_iff {m₁ m₂ : X →₀ ℕ} :
    equivariantDvd G m₁ m₂ ↔ ∃ g : G, Finsupp.equivMapDomain (MulAction.toPerm g) m₁ ≤ m₂ := by
  rw [equivariantDvd_def]
  constructor
  · rintro ⟨g, z, rfl⟩
    exact ⟨g, le_self_add⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, m₂ - Finsupp.equivMapDomain (MulAction.toPerm g) m₁, add_tsub_cancel_of_le hg⟩

private lemma toPerm_mul_eq_trans (g h : G) :
    (MulAction.toPerm (β := X) (g * h)) =
      (MulAction.toPerm h).trans (MulAction.toPerm g) := by
  ext x
  simp [MulAction.toPerm, mul_smul]

private lemma toPerm_one_eq_refl :
    (MulAction.toPerm (β := X) (1 : G)) = Equiv.refl X := by
  ext x
  simp [MulAction.toPerm]

instance instIsPreorderEquivariantDvd : IsPreorder (X →₀ ℕ) (equivariantDvd G) where
  refl m := ⟨1, 0, by simp [toPerm_one_eq_refl]⟩
  trans m₁ m₂ m₃ h₁₂ h₂₃ := by
    obtain ⟨g₁, z₁, rfl⟩ := h₁₂
    obtain ⟨g₂, z₂, rfl⟩ := h₂₃
    refine ⟨g₂ * g₁, Finsupp.equivMapDomain (MulAction.toPerm g₂) z₁ + z₂, ?_⟩
    rw [toPerm_mul_eq_trans, Finsupp.equivMapDomain_trans]
    simp only [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_add, add_assoc]

end EquivariantDvd

section UnitTwisted

open MvPolynomial

variable {k G X : Type*} [CommRing k] [Group G] [MulAction G X]
  [MulSemiringAction G (MvPolynomial X k)]

/-- Under a unit-twisted permutation action of `G` on `MvPolynomial X k`, every monomial `X^m`
is carried by `g` to a unit scalar multiple of `X^(g • m)`. -/
theorem smul_monomial_one_exists_unit
    (hX : ∀ (g : G) (x : X),
      ∃ u : kˣ, g • (MvPolynomial.X x : MvPolynomial X k) =
        MvPolynomial.C (u : k) * MvPolynomial.X (g • x))
    (g : G) (m : X →₀ ℕ) :
    ∃ u : kˣ, g • MvPolynomial.monomial m (1 : k) =
      MvPolynomial.C (u : k) *
        MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g) m) 1 := by
  induction m using Finsupp.induction with
  | zero =>
    refine ⟨1, ?_⟩
    simp [MvPolynomial.monomial_zero']
  | single_add x n m hxm _ ih =>
    obtain ⟨u₁, hu₁⟩ := hX g x
    obtain ⟨u₂, hu₂⟩ := ih
    refine ⟨u₁ ^ n * u₂, ?_⟩
    have hsplit : MvPolynomial.monomial (Finsupp.single x n + m) (1 : k) =
        (MvPolynomial.X x : MvPolynomial X k) ^ n * MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hpow : g • ((MvPolynomial.X x : MvPolynomial X k) ^ n) =
        (g • (MvPolynomial.X x : MvPolynomial X k)) ^ n :=
      map_pow (MulSemiringAction.toRingHom G (MvPolynomial X k) g) _ n
    have hdom : Finsupp.equivMapDomain (MulAction.toPerm g) (Finsupp.single x n + m) =
        Finsupp.single (g • x) n + Finsupp.equivMapDomain (MulAction.toPerm g) m := by
      rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_add,
        ← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_single,
        ← Finsupp.equivMapDomain_eq_mapDomain]
      rfl
    rw [hsplit, smul_mul', hpow, hu₁, hu₂, mul_pow, ← MvPolynomial.C_pow,
      MvPolynomial.X_pow_eq_monomial]
    calc
      MvPolynomial.C ((u₁ : k) ^ n) * MvPolynomial.monomial (Finsupp.single (g • x) n) 1 *
          (MvPolynomial.C (u₂ : k) *
            MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g) m) 1)
        = (MvPolynomial.C ((u₁ : k) ^ n) * MvPolynomial.C (u₂ : k)) *
            (MvPolynomial.monomial (Finsupp.single (g • x) n) (1 : k) *
              MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g) m) 1) := by
          ring
      _ = MvPolynomial.C ((u₁ ^ n * u₂ : kˣ) : k) *
            MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g)
              (Finsupp.single x n + m)) 1 := by
          rw [← MvPolynomial.C_mul, Units.val_mul, Units.val_pow_eq_pow_val,
            MvPolynomial.monomial_mul_monomial, mul_one, hdom]

/-- Coefficient-generalized unit-twisted monomial action formula using `k`-invariance `hC`. -/
theorem smul_monomial_exists_unit
    (hC : ∀ (g : G) (r : k), g • (MvPolynomial.C r : MvPolynomial X k) = MvPolynomial.C r)
    (hX : ∀ (g : G) (x : X),
      ∃ u : kˣ, g • (MvPolynomial.X x : MvPolynomial X k) =
        MvPolynomial.C (u : k) * MvPolynomial.X (g • x))
    (g : G) (m : X →₀ ℕ) (c : k) :
    ∃ u : kˣ, g • MvPolynomial.monomial m c =
      MvPolynomial.C (u : k) *
        MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g) m) c := by
  obtain ⟨u, hu⟩ := smul_monomial_one_exists_unit hX g m
  refine ⟨u, ?_⟩
  have hcm : ∀ d : X →₀ ℕ,
      MvPolynomial.monomial d c = MvPolynomial.C c * MvPolynomial.monomial d 1 := fun d ↦ by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hcm m, smul_mul', hC, hu, hcm (Finsupp.equivMapDomain (MulAction.toPerm g) m)]
  ring

private lemma coeff_C_mul_monomial_one_eq_zero_of_not_le {c : k} {d w : X →₀ ℕ}
    (hnd : ¬ d ≤ w) :
    (MvPolynomial.C c * MvPolynomial.monomial d (1 : k)).coeff w = 0 := by
  classical
  rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  exact ite_eq_right_iff.2 (fun hdw ↦ False.elim (hnd hdw.ge))

/-- For a unit-twisted permutation action over a nontrivial commutative ring `k`, a monomial `X^u`
lies in the `G`-stable ideal generated by `{X^m : m ∈ S}` if and only if some `m ∈ S`
equivariantly divides `u`. -/
theorem monomial_one_mem_stableClosure_iff [Nontrivial k]
    (hX : ∀ (g : G) (x : X),
      ∃ u : kˣ, g • (MvPolynomial.X x : MvPolynomial X k) =
        MvPolynomial.C (u : k) * MvPolynomial.X (g • x))
    (S : Set (X →₀ ℕ)) (u : X →₀ ℕ) :
    MvPolynomial.monomial u (1 : k) ∈
        Ideal.stableClosure G ((fun m ↦ MvPolynomial.monomial m (1 : k)) '' S) ↔
      ∃ m ∈ S, equivariantDvd G m u := by
  constructor
  · intro hu
    by_contra hno
    rw [Ideal.stableClosure_def] at hu
    have hcoeff : ∀ (p : MvPolynomial X k),
        p ∈ _root_.Ideal.span
          (⋃ g : G, (g • ·) '' ((fun m ↦ MvPolynomial.monomial m (1 : k)) '' S)) →
        ∀ w ≤ u, p.coeff w = 0 := by
      intro p hp
      refine Submodule.span_induction (p := fun q _ ↦ ∀ w ≤ u, q.coeff w = 0) ?_
        (fun w _ ↦ by simp)
        (fun a b _ _ ha hb w hw ↦ by simp [ha w hw, hb w hw]) ?_ hp
      · intro y hy w hwu
        rcases Set.mem_iUnion.1 hy with ⟨g, _, ⟨m, hm, rfl⟩, rfl⟩
        obtain ⟨v, hv⟩ := smul_monomial_one_exists_unit hX g m
        dsimp only
        rw [hv]
        refine coeff_C_mul_monomial_one_eq_zero_of_not_le ?_
        intro hle
        exact hno ⟨m, hm, (equivariantDvd_iff G).2 ⟨g, hle.trans hwu⟩⟩
      · intro q a _ ha w hwu
        classical
        rw [smul_eq_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨e₁, e₂⟩ he ↦ ?_
        rw [Finset.mem_antidiagonal] at he
        have he₂ : e₂ ≤ u := (he ▸ le_add_self : e₂ ≤ w).trans hwu
        rw [ha e₂ he₂, mul_zero]
    have h1 := hcoeff _ hu u le_rfl
    classical
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at h1
    exact one_ne_zero h1
  · rintro ⟨m, hm, g, z, rfl⟩
    obtain ⟨v, hv⟩ := smul_monomial_one_exists_unit hX g m
    have hmem : g • MvPolynomial.monomial m (1 : k) ∈
        Ideal.stableClosure G ((fun m ↦ MvPolynomial.monomial m (1 : k)) '' S) :=
      Ideal.smul_mem_stableClosure G g ⟨m, hm, rfl⟩
    have hmul := _root_.Ideal.mul_mem_left _
      (MvPolynomial.C ((v⁻¹ : kˣ) : k) * MvPolynomial.monomial z (1 : k)) hmem
    rw [hv] at hmul
    convert hmul using 1
    calc
      MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g) m + z) (1 : k)
        = MvPolynomial.monomial z 1 *
            MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g) m) 1 := by
          rw [MvPolynomial.monomial_mul_monomial, mul_one, add_comm]
      _ = (MvPolynomial.C ((v⁻¹ : kˣ) : k) * MvPolynomial.C (v : k)) *
            (MvPolynomial.monomial z 1 *
              MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g) m) 1) := by
          rw [← MvPolynomial.C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
          simp
      _ = MvPolynomial.C ((v⁻¹ : kˣ) : k) * MvPolynomial.monomial z 1 *
            (MvPolynomial.C (v : k) *
              MvPolynomial.monomial (Finsupp.equivMapDomain (MulAction.toPerm g) m) 1) := by
          ring

/-- A bad sequence `m : ℕ → (X →₀ ℕ)` (no `m i |_G m j` for `i < j`) yields a strictly ascending
chain of `G`-stable ideals in `MvPolynomial X k`. -/
theorem strictMono_stableClosure_of_not_equivariantDvd [Nontrivial k]
    (hX : ∀ (g : G) (x : X),
      ∃ u : kˣ, g • (MvPolynomial.X x : MvPolynomial X k) =
        MvPolynomial.C (u : k) * MvPolynomial.X (g • x))
    {m : ℕ → (X →₀ ℕ)} (hm : ∀ i j : ℕ, i < j → ¬ equivariantDvd G (m i) (m j)) :
    StrictMono (fun n : ℕ ↦
      Ideal.stableClosure G ((fun i ↦ MvPolynomial.monomial (m i) (1 : k)) '' Set.Iio n)) := by
  intro a b hab
  refine lt_of_le_of_ne
    (Ideal.stableClosure_mono G (Set.image_mono (Set.Iio_subset_Iio hab.le))) ?_
  intro heq
  have himg : (fun i ↦ MvPolynomial.monomial (m i) (1 : k)) '' Set.Iio a =
      (fun d ↦ MvPolynomial.monomial d (1 : k)) '' (m '' Set.Iio a) := by
    rw [Set.image_image]
  have hmem : MvPolynomial.monomial (m a) (1 : k) ∈
      Ideal.stableClosure G ((fun i ↦ MvPolynomial.monomial (m i) (1 : k)) '' Set.Iio a) := by
    dsimp only at heq
    rw [heq]
    exact Ideal.mem_stableClosure_of_mem G ⟨a, hab, rfl⟩
  rw [himg, monomial_one_mem_stableClosure_iff hX] at hmem
  rcases hmem with ⟨d, ⟨i, hi, rfl⟩, hdvd⟩
  exact hm i a hi hdvd

/-- A bad sequence for `|_G` rules out `G`-equivariant Noetherianity of `MvPolynomial X k`. -/
theorem not_isEquivariantlyNoetherian_of_not_equivariantDvd [Nontrivial k]
    (hX : ∀ (g : G) (x : X),
      ∃ u : kˣ, g • (MvPolynomial.X x : MvPolynomial X k) =
        MvPolynomial.C (u : k) * MvPolynomial.X (g • x))
    {m : ℕ → (X →₀ ℕ)} (hm : ∀ i j : ℕ, i < j → ¬ equivariantDvd G (m i) (m j)) :
    ¬ Ring.IsEquivariantlyNoetherian G (MvPolynomial X k) := by
  rw [Ring.isEquivariantlyNoetherian_iff_not_exists_strictMono]
  exact not_not.2 ⟨_, strictMono_stableClosure_of_not_equivariantDvd hX hm,
    fun n ↦ Ideal.isStable_stableClosure G _⟩

/-- Aschenbrenner--Hillar criterion: if the equivariant monomial divisibility quasi-order `|_G` on
`X →₀ ℕ` is not well-quasi-ordered, then `MvPolynomial X k` is not `G`-equivariantly Noetherian
for any unit-twisted permutation action over a nontrivial commutative ring `k`. -/
theorem not_isEquivariantlyNoetherian_of_not_wellQuasiOrdered [Nontrivial k]
    (hX : ∀ (g : G) (x : X),
      ∃ u : kˣ, g • (MvPolynomial.X x : MvPolynomial X k) =
        MvPolynomial.C (u : k) * MvPolynomial.X (g • x))
    (hnwqo : ¬ WellQuasiOrdered (equivariantDvd G (X := X))) :
    ¬ Ring.IsEquivariantlyNoetherian G (MvPolynomial X k) := by
  rw [WellQuasiOrdered] at hnwqo
  push Not at hnwqo
  obtain ⟨m, hm⟩ := hnwqo
  exact not_isEquivariantlyNoetherian_of_not_equivariantDvd hX hm

end UnitTwisted

/-! ### 5. Colexicographic monomial order and failure of left-to-right lex on `ℕ` -/

section Colex

/-- The colexicographic monomial order on `X →₀ ℕ` for any well-ordered type
`(X, LinearOrder, WellFoundedLT)`, obtained by transporting `MonomialOrder.lex` on `Xᵒᵈ` along
`Finsupp.domCongr OrderDual.toDual`. -/
@[expose]
noncomputable def colex {X : Type*} [LinearOrder X] [WellFoundedLT X] : MonomialOrder X where
  syn := (_root_.MonomialOrder.lex (σ := Xᵒᵈ)).syn
  addCommMonoidSyn := (_root_.MonomialOrder.lex (σ := Xᵒᵈ)).addCommMonoidSyn
  linearOrderSyn := (_root_.MonomialOrder.lex (σ := Xᵒᵈ)).linearOrderSyn
  isOrderedAddMonoid_syn := (_root_.MonomialOrder.lex (σ := Xᵒᵈ)).isOrderedAddMonoid_syn
  toSyn := (Finsupp.domCongr OrderDual.toDual).trans (_root_.MonomialOrder.lex (σ := Xᵒᵈ)).toSyn
  toSyn_monotone := by
    intro a b hab
    apply (_root_.MonomialOrder.lex (σ := Xᵒᵈ)).toSyn_monotone
    intro x
    exact hab (OrderDual.ofDual x)
  wellFoundedLT_syn := (_root_.MonomialOrder.lex (σ := Xᵒᵈ)).wellFoundedLT_syn

open scoped _root_.MonomialOrder

/-- Colexicographic strict comparison `m₁ ≺[colex] m₂` compares at the largest `x : X` where
`m₁ x ≠ m₂ x`. -/
theorem colex_lt_iff {X : Type*} [LinearOrder X] [WellFoundedLT X] {m₁ m₂ : X →₀ ℕ} :
    m₁ ≺[colex] m₂ ↔ ∃ x : X, (∀ y : X, x < y → m₁ y = m₂ y) ∧ m₁ x < m₂ x := by
  change toLex (Finsupp.domCongr OrderDual.toDual m₁) <
    toLex (Finsupp.domCongr OrderDual.toDual m₂) ↔ _
  rw [Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨i, hi, hlt⟩
    refine ⟨OrderDual.ofDual i, fun y hy ↦ ?_, hlt⟩
    exact hi (OrderDual.toDual y) hy
  · rintro ⟨x, hx, hlt⟩
    refine ⟨OrderDual.toDual x, fun j hj ↦ ?_, hlt⟩
    exact hx (OrderDual.ofDual j) hj

/-- Colexicographic weak comparison `m₁ ≼[colex] m₂`. -/
theorem colex_le_iff {X : Type*} [LinearOrder X] [WellFoundedLT X] {m₁ m₂ : X →₀ ℕ} :
    m₁ ≼[colex] m₂ ↔ m₁ = m₂ ∨ m₁ ≺[colex] m₂ :=
  le_iff_eq_or_lt.trans (or_congr_left (colex (X := X)).toSyn.injective.eq_iff)

/-- Under `PaperLib.MonomialOrder.colex`, single variables are strictly monotone:
`X x ≺[colex] X y ↔ x < y`. -/
theorem colex_single_lt_iff {X : Type*} [LinearOrder X] [WellFoundedLT X] {x y : X} :
    Finsupp.single x 1 ≺[colex] Finsupp.single y 1 ↔ x < y := by
  rw [colex_lt_iff]
  constructor
  · rintro ⟨z, hz, hlt⟩
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hxy
    · simp at hlt
    · exfalso
      rcases lt_trichotomy z x with hzx | rfl | hxz
      · have hzx' := hz x hzx
        simp [hyx.ne'] at hzx'
      · simp [hyx.ne] at hlt
      · have hyz : y < z := hyx.trans hxz
        simp [hxz.ne', hyz.ne'] at hlt
  · intro hxy
    refine ⟨y, fun z hzy ↦ ?_, ?_⟩
    · simp [(hxy.trans hzy).ne', hzy.ne']
    · simp [hxy.ne]

/-- Left-to-right lexicographic order on `ℕ →₀ ℕ` is not well-founded, witnessed by the infinite
descending chain `n ↦ toLex (Finsupp.single n 1)`. -/
theorem not_wellFoundedLT_lex_finsupp_nat : ¬ WellFoundedLT (Lex (ℕ →₀ ℕ)) := by
  intro hwf
  let f : ℕ → Lex (ℕ →₀ ℕ) := fun n ↦ toLex (Finsupp.single n 1)
  have hanti : StrictAnti f := Finsupp.Lex.single_strictAnti
  obtain ⟨m, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range f) ⟨f 0, 0, rfl⟩
  exact hmin (f (n + 1)) ⟨n + 1, rfl⟩ (hanti (Nat.lt_succ_self n))

end Colex

end MonomialOrder

/-! ### 6. Concrete nontrivial witnesses -/

namespace Ring

/-- The trivial `MulSemiringAction` of a monoid `G` on a semiring `R`. -/
@[expose, instance_reducible]
def trivialMulSemiringAction (G R : Type*) [Monoid G] [Semiring R] : MulSemiringAction G R where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Any `MulSemiringAction` of the trivial group `Multiplicative (ULift Unit)` on `MvPolynomial ℕ ℚ`
fails to be equivariantly Noetherian, witnessed by the incomparable monomial sequence
`n ↦ Finsupp.single n 1`. -/
theorem not_isEquivariantlyNoetherian_multiplicative_ulift_unit
    [inst : MulSemiringAction (Multiplicative (ULift Unit)) (MvPolynomial ℕ ℚ)] :
    ¬ IsEquivariantlyNoetherian (Multiplicative (ULift Unit)) (MvPolynomial ℕ ℚ) := by
  let _instNat : MulAction (Multiplicative (ULift Unit)) ℕ :=
    { smul := fun _ n ↦ n
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have hX : ∀ (g : _) (x : ℕ),
      ∃ u : ℚˣ, @HSMul.hSMul _ _ _ (@instHSMul _ _ inst.toSMul) g
          (MvPolynomial.X x : MvPolynomial ℕ ℚ) =
        MvPolynomial.C (u : ℚ) *
          MvPolynomial.X (@HSMul.hSMul _ _ _ (@instHSMul _ _ _instNat.toSMul) g x) :=
    fun g x ↦ by
      refine ⟨1, ?_⟩
      have hg : g = 1 := Subsingleton.elim _ _
      rw [hg, one_smul]
      change MvPolynomial.X x = MvPolynomial.C (1 : ℚ) * MvPolynomial.X x
      simp
  refine @MonomialOrder.not_isEquivariantlyNoetherian_of_not_equivariantDvd
    ℚ _ ℕ _ _ _instNat inst _ hX (fun n ↦ Finsupp.single n 1) ?_
  intro i j hij ⟨g, z, hz⟩
  have hgi : Finsupp.equivMapDomain (@MulAction.toPerm _ _ _ _instNat g) (Finsupp.single i 1) =
      Finsupp.single i 1 := by
    have hg : g = 1 := Subsingleton.elim _ _
    rw [hg]
    simp [MulAction.toPerm, Finsupp.equivMapDomain_single]
  rw [hgi] at hz
  have hle : Finsupp.single i 1 ≤ Finsupp.single j 1 := hz ▸ le_self_add
  have hi : (1 : ℕ) ≤ (Finsupp.single j 1) i := by simpa using hle i
  rw [Finsupp.single_apply] at hi
  split_ifs at hi with hij'
  · exact hij.ne hij'
  · omega

/-- Explicit inhabited witness of a `MulSemiringAction` of `Multiplicative (ULift Unit)` on
`MvPolynomial ℕ ℚ` that is not equivariantly Noetherian. -/
theorem exists_mulSemiringAction_not_isEquivariantlyNoetherian_multiplicative_ulift_unit :
    ∃ (_ : MulSemiringAction (Multiplicative (ULift Unit)) (MvPolynomial ℕ ℚ)),
      ¬ IsEquivariantlyNoetherian (Multiplicative (ULift Unit)) (MvPolynomial ℕ ℚ) :=
  ⟨trivialMulSemiringAction _ _,
    @not_isEquivariantlyNoetherian_multiplicative_ulift_unit (trivialMulSemiringAction _ _)⟩

end Ring

end PaperLib

end

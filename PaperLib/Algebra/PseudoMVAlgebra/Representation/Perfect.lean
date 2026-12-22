module

public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection

/-!
# Lexicographic Unit Intervals and Strongly $(H, u)$-Perfect Pseudo MV-Algebras

This module develops lexicographic unit-interval pseudo MV-algebras
`UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩`, restricted kernel $\ell$-groups on
`(f : K →+ H).ker`, $(H, u)$-perfect and strongly $(H, u)$-perfect Georgescu–Iorgulescu pseudo
MV-algebras (`PseudoMVAlgebra.IsPerfect`, `PseudoMVAlgebra.IsStronglyPerfect`), and the
bidirectional lexicographic representation theorem over nontrivial linearly ordered commutative
unital $\ell$-groups `(H, u)`.

## Main declarations

- `LatticeAddMonoidHom.instLatticeKer`, `LatticeAddMonoidHom.instAddLeftMonoKer`,
  `LatticeAddMonoidHom.instAddRightMonoKer`: restricted $\ell$-group instances on kernels.
- `LexLatticeProd.zero_le_mk_zero`, `LexLatticeProd.instFactZeroLeMkZero`, `LexLatticeProd.inlHom`,
  `LexLatticeProd.inlUnitalHom`, `LexLatticeProd.fstUnitalHom`,
  `LexLatticeProd.quotientKerFstUnitalIso`, `LexLatticeProd.mem_Icc_zero_mk_zero_iff`.
- `UnitIntervalPseudoMV.lexInlHom`, `UnitIntervalPseudoMV.lexFstHom`,
  `UnitIntervalPseudoMV.lexFstHom_comp_lexInlHom`, `UnitIntervalPseudoMV.lexFstHom_surjective`,
  `UnitIntervalPseudoMV.lexFstHom_eq_zero_iff`, `UnitIntervalPseudoMV.lexInlEquivOfSubsingleton`,
  `UnitIntervalPseudoMV.lexQuotientKerFstEquiv`,
  `UnitIntervalPseudoMV.mem_unitInterval_lexLatticeProd_iff`.
- `PseudoMVAlgebra.IsPerfectDecomposition`, `PseudoMVAlgebra.IsStrongPerfectSection`,
  `PseudoMVAlgebra.IsPerfect`, `PseudoMVAlgebra.IsStronglyPerfect`,
  `PseudoMVAlgebra.isPerfect_iff_exists_surjective_hom`,
  `PseudoMVAlgebra.IsStronglyPerfect.isPerfect`,
  `PseudoMVAlgebra.IsStronglyPerfect.isSymmetricPseudoMV`,
  `PseudoMVEquiv.isPerfect_iff`, `PseudoMVEquiv.isStronglyPerfect_iff`.
- `UnitIntervalPseudoMV.isStronglyPerfect_lexLatticeProd`,
  `PseudoMVAlgebra.isStronglyPerfect_iff_exists_lexLatticeProd_equiv`,
  `PseudoMVAlgebra.isStronglyPerfect_int_one_lexLatticeProd`,
  `PseudoMVAlgebra.TwistChang.isPerfect_int_one`,
  `PseudoMVAlgebra.TwistChang.not_isStronglyPerfect_int_one`,
  `PseudoMVAlgebra.ThreeChain.not_isPerfect_int_one`,
  `PseudoMVAlgebra.ThreeChain.not_isStronglyPerfect_int_one`.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section KernelLatticeGroup
namespace LatticeAddMonoidHom
variable {K H : Type*} [AddGroup K] [Lattice K] [AddGroup H] [Lattice H]

/-- The additive kernel `(f : K →+ H).ker` of a `LatticeAddMonoidHom` is closed under `⊔`. -/
theorem sup_mem_ker (f : LatticeAddMonoidHom K H) {a b : K}
    (ha : a ∈ (f : K →+ H).ker) (hb : b ∈ (f : K →+ H).ker) : a ⊔ b ∈ (f : K →+ H).ker := by
  rw [AddMonoidHom.mem_ker] at ha hb ⊢; change f (a ⊔ b) = 0
  rw [map_sup, show f a = 0 from ha, show f b = 0 from hb, sup_idem]

/-- The additive kernel `(f : K →+ H).ker` of a `LatticeAddMonoidHom` is closed under `⊓`. -/
theorem inf_mem_ker (f : LatticeAddMonoidHom K H) {a b : K}
    (ha : a ∈ (f : K →+ H).ker) (hb : b ∈ (f : K →+ H).ker) : a ⊓ b ∈ (f : K →+ H).ker := by
  rw [AddMonoidHom.mem_ker] at ha hb ⊢; change f (a ⊓ b) = 0
  rw [map_inf, show f a = 0 from ha, show f b = 0 from hb, inf_idem]

/-- Restricted sublattice structure on `(f : K →+ H).ker` for a `LatticeAddMonoidHom`. -/
instance instLatticeKer (f : LatticeAddMonoidHom K H) : Lattice (f : K →+ H).ker :=
  { Subtype.partialOrder _ with
    sup := fun a b ↦ ⟨a.val ⊔ b.val, f.sup_mem_ker a.property b.property⟩
    inf := fun a b ↦ ⟨a.val ⊓ b.val, f.inf_mem_ker a.property b.property⟩
    le_sup_left := fun _ _ ↦ le_sup_left, le_sup_right := fun _ _ ↦ le_sup_right
    sup_le := fun _ _ _ ↦ sup_le, inf_le_left := fun _ _ ↦ inf_le_left
    inf_le_right := fun _ _ ↦ inf_le_right, le_inf := fun _ _ _ ↦ le_inf }

/-- Coercion of a binary join in `(f : K →+ H).ker` to `K`. -/
@[simp, grind =] lemma coe_sup_ker (f : LatticeAddMonoidHom K H) (a b : (f : K →+ H).ker) :
    ((a ⊔ b : (f : K →+ H).ker) : K) = (a : K) ⊔ (b : K) := rfl

/-- Coercion of a binary meet in `(f : K →+ H).ker` to `K`. -/
@[simp, grind =] lemma coe_inf_ker (f : LatticeAddMonoidHom K H) (a b : (f : K →+ H).ker) :
    ((a ⊓ b : (f : K →+ H).ker) : K) = (a : K) ⊓ (b : K) := rfl

/-- Left translation monotonicity on `(f : K →+ H).ker`. -/
instance instAddLeftMonoKer [AddLeftMono K] (f : LatticeAddMonoidHom K H) :
    AddLeftMono (f : K →+ H).ker where
  elim a _ _ h := add_le_add_right (Subtype.coe_le_coe.mpr h) (a : K)

/-- Right translation monotonicity on `(f : K →+ H).ker`. -/
instance instAddRightMonoKer [AddRightMono K] (f : LatticeAddMonoidHom K H) :
    AddRightMono (f : K →+ H).ker where
  elim a _ _ h := add_le_add_left (Subtype.coe_le_coe.mpr h) (a : K)
end LatticeAddMonoidHom
end KernelLatticeGroup

section LexicographicUnitalMorphisms
namespace LexLatticeProd
section BasicMorphisms
variable {H G : Type*} [AddGroup H] [LinearOrder H] [AddGroup G] [Lattice G]

/-- Whenever `0 ≤ u` in `H`, one has `(0 : LexLatticeProd H G) ≤ ⟨u, 0⟩`. -/
theorem zero_le_mk_zero {u : H} (hu : 0 ≤ u) : (0 : LexLatticeProd H G) ≤ ⟨u, 0⟩ :=
  le_iff.mpr ((lt_or_eq_of_le hu).imp id fun h ↦ ⟨h, le_rfl⟩)

/-- `Fact ((0 : LexLatticeProd H G) ≤ ⟨u, 0⟩)` instance from `[Fact (0 ≤ u)]`. -/
instance instFactZeroLeMkZero {u : H} [Fact (0 ≤ u)] :
    Fact ((0 : LexLatticeProd H G) ≤ ⟨u, 0⟩) := ⟨zero_le_mk_zero Fact.out⟩

variable (H G) in
/-- Zero-fiber section `h ↦ ⟨h, 0⟩` into `LexLatticeProd H G` as a `LatticeAddMonoidHom`. -/
def inlHom : LatticeAddMonoidHom H (LexLatticeProd H G) where
  toFun h := ⟨h, 0⟩
  map_zero' := rfl
  map_add' _ _ := ext rfl (add_zero (0 : G)).symm
  map_sup' a b := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    exacts [by rw [sup_eq_right.mpr hlt.le, sup_of_lt hlt], by rw [sup_idem, sup_same, sup_idem],
      by rw [sup_eq_left.mpr hgt.le, sup_of_gt hgt]]
  map_inf' a b := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    exacts [by rw [inf_eq_left.mpr hlt.le, inf_of_lt hlt], by rw [inf_idem, inf_same, inf_idem],
      by rw [inf_eq_right.mpr hgt.le, inf_of_gt hgt]]

/-- Evaluation of `inlHom H G` at `h : H`. -/
@[simp, grind =] lemma inlHom_apply (h : H) : inlHom H G h = ⟨h, 0⟩ := rfl

/-- Definitional coercion of `inlHom H G` to `fun h ↦ ⟨h, 0⟩`. -/
lemma inlHom_def : ⇑(inlHom H G) = fun h ↦ ⟨h, 0⟩ := rfl

/-- The zero-fiber section `LexLatticeProd.inlHom H G` is injective. -/
theorem inlHom_injective : Function.Injective (inlHom H G) := fun _ _ h ↦ congrArg fst h

/-- `fstHom H G` is a left inverse to `inlHom H G`. -/
@[simp, grind =] theorem fstHom_comp_inlHom :
    (fstHom H G).comp (inlHom H G) = LatticeAddMonoidHom.id H := LatticeAddMonoidHom.ext fun _ ↦ rfl

variable (G) in
/-- Zero-fiber unital $\ell$-group homomorphism `(H, u) → (LexLatticeProd H G, ⟨u, 0⟩)`. -/
def inlUnitalHom (u : H) : UnitalLatticeAddMonoidHom H (LexLatticeProd H G) u ⟨u, 0⟩ :=
  ⟨inlHom H G, rfl⟩

/-- Evaluation of `inlUnitalHom G u` at `h : H`. -/
@[simp, grind =] lemma inlUnitalHom_apply (u h : H) : inlUnitalHom G u h = ⟨h, 0⟩ := rfl

/-- Definitional unfolding of `inlUnitalHom G u`. -/
lemma inlUnitalHom_def (u : H) : inlUnitalHom G u = ⟨inlHom H G, rfl⟩ := rfl

variable (G) in
/-- First-coordinate unital $\ell$-group homomorphism `(LexLatticeProd H G, ⟨u, 0⟩) → (H, u)`. -/
def fstUnitalHom (u : H) : UnitalLatticeAddMonoidHom (LexLatticeProd H G) H ⟨u, 0⟩ u :=
  ⟨fstHom H G, rfl⟩

/-- Evaluation of `fstUnitalHom G u` at `p : LexLatticeProd H G`. -/
@[simp, grind =] lemma fstUnitalHom_apply (u : H) (p : LexLatticeProd H G) :
    fstUnitalHom G u p = p.fst := rfl

/-- Definitional unfolding of `fstUnitalHom G u`. -/
lemma fstUnitalHom_def (u : H) : fstUnitalHom G u = ⟨fstHom H G, rfl⟩ := rfl

/-- `fstUnitalHom G u` composed with `inlUnitalHom G u` is the identity on `(H, u)`. -/
@[simp, grind =] theorem fstUnitalHom_comp_inlUnitalHom (u : H) :
    (fstUnitalHom G u).comp (inlUnitalHom G u) = UnitalLatticeAddMonoidHom.id H u :=
  UnitalLatticeAddMonoidHom.ext fun _ ↦ rfl

/-- Three-case membership criterion for `[0, ⟨u, 0⟩]` in `LexLatticeProd H G` when `0 < u`:
`0 ≤ ⟨h, g⟩ ≤ ⟨u, 0⟩` iff `(h = 0 ∧ 0 ≤ g) ∨ (0 < h ∧ h < u) ∨ (h = u ∧ g ≤ 0)`. -/
theorem mem_Icc_zero_mk_zero_iff {u : H} (hu : 0 < u) (h : H) (g : G) :
    ((0 : LexLatticeProd H G) ≤ ⟨h, g⟩ ∧ (⟨h, g⟩ : LexLatticeProd H G) ≤ ⟨u, 0⟩) ↔
      (h = 0 ∧ 0 ≤ g) ∨ (0 < h ∧ h < u) ∨ (h = u ∧ g ≤ 0) := by
  rw [le_iff, le_iff]; dsimp only [zero_fst, zero_snd]; refine ⟨?_, ?_⟩
  · rintro ⟨h0 | ⟨rfl, hg0⟩, hlu | ⟨rfl, hgu⟩⟩
    exacts [Or.inr (Or.inl ⟨h0, hlu⟩), Or.inr (Or.inr ⟨rfl, hgu⟩),
      Or.inl ⟨rfl, hg0⟩, Or.inl ⟨rfl, hg0⟩]
  · rintro (⟨rfl, hg0⟩ | ⟨h0, hlu⟩ | ⟨rfl, hgu⟩)
    exacts [⟨Or.inr ⟨rfl, hg0⟩, Or.inl hu⟩, ⟨Or.inl h0, Or.inl hlu⟩,
      ⟨Or.inl hu, Or.inr ⟨rfl, hgu⟩⟩]
end BasicMorphisms

/-- Every zero-fiber element `⟨a, 0⟩` of `LexLatticeProd A G` with `A` commutative lies in the
additive center of `LexLatticeProd A G` (even when `G` is non-commutative). -/
theorem inl_mem_center {A G : Type*} [AddCommGroup A] [AddGroup G] (a : A) :
    (⟨a, 0⟩ : LexLatticeProd A G) ∈ AddSubgroup.center (LexLatticeProd A G) :=
  AddSubgroup.mem_center_iff.mpr fun p ↦
    ext (add_comm p.fst a) ((add_zero p.snd).trans (zero_add p.snd).symm)

section QuotientIso
variable {H G : Type*} [AddGroup H] [LinearOrder H] [AddLeftMono H] [AddRightMono H]
  [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]

variable (G) in
/-- Canonical unital $\ell$-group isomorphism identifying the quotient of `LexLatticeProd H G`
modulo `(fstHom H G : LexLatticeProd H G →+ H).ker` (`= {0} × G`) with `(H, u)`. -/
def quotientKerFstUnitalIso (u : H) :
    UnitalOrderAddMonoidIso
      (LexLatticeProd H G ⧸ (fstHom H G : LexLatticeProd H G →+ H).ker) H
      (QuotientAddGroup.mk (s := (fstHom H G : LexLatticeProd H G →+ H).ker) ⟨u, 0⟩) u :=
  let fwd := (fstHom H G).quotientLift (fstHom H G : LexLatticeProd H G →+ H).ker le_rfl
  let inv := (LatticeAddMonoidHom.mkQ (fstHom H G : LexLatticeProd H G →+ H).ker).comp (inlHom H G)
  have hleft : ∀ q, inv (fwd q) = q := fun q ↦
    QuotientAddGroup.induction_on q fun p ↦
      (QuotientAddGroup.eq (s := (fstHom H G : LexLatticeProd H G →+ H).ker)).mpr
        (neg_add_cancel p.fst)
  { toOrderAddMonoidIso :=
      { toAddEquiv := ⟨⟨fwd, inv, hleft, fun _ ↦ rfl⟩, map_add fwd⟩
        map_le_map_iff' {x y} :=
          ⟨fun h ↦ by
            have hm := sup_eq_right.mp ((map_sup inv (fwd x) (fwd y)).symm.trans
              (congrArg inv (sup_eq_right.mpr h)))
            rwa [hleft x, hleft y] at hm,
           fun h ↦ sup_eq_right.mp ((map_sup fwd x y).symm.trans
             (congrArg fwd (sup_eq_right.mpr h)))⟩ }
    map_unit' := rfl }

/-- Evaluation of `quotientKerFstUnitalIso G u` on a coset of `p : LexLatticeProd H G`. -/
@[simp, grind =] lemma quotientKerFstUnitalIso_mk (u : H) (p : LexLatticeProd H G) :
    quotientKerFstUnitalIso G u
      (p : LexLatticeProd H G ⧸ (fstHom H G : LexLatticeProd H G →+ H).ker) = p.fst := rfl

/-- Inverse evaluation of `quotientKerFstUnitalIso G u` at `h : H`. -/
@[simp, grind =] lemma quotientKerFstUnitalIso_symm_apply (u h : H) :
    (quotientKerFstUnitalIso G u).symm h =
      ((⟨h, 0⟩ : LexLatticeProd H G) :
        LexLatticeProd H G ⧸ (fstHom H G : LexLatticeProd H G →+ H).ker) := rfl

/-- Definitional coercion of `quotientKerFstUnitalIso G u` to the quotient lift of `fstHom H G`. -/
lemma quotientKerFstUnitalIso_def (u : H) :
    ⇑(quotientKerFstUnitalIso G u) =
      ⇑((fstHom H G).quotientLift (fstHom H G : LexLatticeProd H G →+ H).ker le_rfl) := rfl
end QuotientIso
end LexLatticeProd
end LexicographicUnitalMorphisms

section LexicographicUnitIntervals
namespace UnitIntervalPseudoMV
section Morphisms
variable {H G : Type*}
  [AddGroup H] [LinearOrder H] [AddLeftMono H] [AddRightMono H]
  [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G] {u : H} [Fact (0 ≤ u)]

variable (G) in
/-- Zero-fiber section homomorphism
$\iota_{\mathrm{lex}} : \Gamma(H, u) \to \Gamma(H \times_{\mathrm{lex}} G, (u, 0))$
(`h ↦ ⟨h, 0⟩`). -/
def lexInlHom :
    PseudoMVHom (UnitIntervalPseudoMV H u) (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) :=
  mapHom (LexLatticeProd.inlUnitalHom G u)

/-- Underlying group value of `lexInlHom G x`. -/
@[simp, grind =] lemma val_lexInlHom_apply (x : UnitIntervalPseudoMV H u) :
    (lexInlHom G x).val = ⟨x.val, 0⟩ := rfl

/-- Definitional unfolding of `lexInlHom G`. -/
lemma lexInlHom_def :
    lexInlHom (H := H) (u := u) G = mapHom (LexLatticeProd.inlUnitalHom G u) := rfl

/-- First-coordinate homomorphism
$\pi_{\mathrm{lex}} : \Gamma(H \times_{\mathrm{lex}} G, (u, 0)) \to \Gamma(H, u)$
(`⟨h, g⟩ ↦ h`). -/
def lexFstHom :
    PseudoMVHom (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) (UnitIntervalPseudoMV H u) :=
  mapHom (LexLatticeProd.fstUnitalHom G u)

/-- Underlying group value of `lexFstHom x`. -/
@[simp, grind =] lemma val_lexFstHom_apply (x : UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) :
    (lexFstHom x).val = x.val.fst := rfl

/-- Definitional unfolding of `lexFstHom`. -/
lemma lexFstHom_def :
    (lexFstHom : PseudoMVHom (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩)
      (UnitIntervalPseudoMV H u)) = mapHom (LexLatticeProd.fstUnitalHom G u) := rfl

/-- $\pi_{\mathrm{lex}} \circ \iota_{\mathrm{lex}} = \mathrm{Id}_{\Gamma(H, u)}$. -/
@[simp, grind =] theorem lexFstHom_comp_lexInlHom :
    (lexFstHom (H := H) (G := G) (u := u)).comp (lexInlHom G) =
      PseudoMVHom.id (UnitIntervalPseudoMV H u) := by
  rw [lexFstHom_def, lexInlHom_def, ← mapHom_comp,
    LexLatticeProd.fstUnitalHom_comp_inlUnitalHom, mapHom_id]

/-- Pointwise left-inverse law `lexFstHom (lexInlHom G x) = x`. -/
@[simp, grind =] theorem lexFstHom_lexInlHom (x : UnitIntervalPseudoMV H u) :
    lexFstHom (lexInlHom G x) = x := DFunLike.congr_fun lexFstHom_comp_lexInlHom x

/-- `lexInlHom G` is injective. -/
theorem lexInlHom_injective : Function.Injective (lexInlHom (H := H) (u := u) G) :=
  Function.LeftInverse.injective lexFstHom_lexInlHom

/-- `lexFstHom` is surjective onto `UnitIntervalPseudoMV H u`. -/
theorem lexFstHom_surjective : Function.Surjective (lexFstHom (H := H) (G := G) (u := u)) :=
  fun x ↦ ⟨lexInlHom G x, lexFstHom_lexInlHom x⟩

/-- Kernel characterization of $\pi_{\mathrm{lex}}$: `lexFstHom x = 0` iff `x.val = ⟨0, g⟩` for
some `0 ≤ g` in `G`. -/
theorem lexFstHom_eq_zero_iff (x : UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) :
    lexFstHom x = 0 ↔ ∃ g : G, 0 ≤ g ∧ x.val = ⟨0, g⟩ := by
  rw [UnitIntervalPseudoMV.ext_iff, val_lexFstHom_apply, val_zero]
  refine ⟨fun hx ↦ ?_, fun ⟨g, _, hval⟩ ↦ by rw [hval]⟩
  have hnonneg := LexLatticeProd.le_iff.mp x.val_nonneg; rw [hx] at hnonneg
  exact hnonneg.elim (fun hlt ↦ absurd hlt (lt_irrefl (0 : H)))
    fun ⟨_, hg0⟩ ↦ ⟨x.val.snd, hg0, LexLatticeProd.ext hx rfl⟩

variable (G) in
/-- When `[Subsingleton G]`, $\iota_{\mathrm{lex}}$ upgrades to an isomorphism
$\Gamma(H, u) \simeq \Gamma(H \times_{\mathrm{lex}} G, (u, 0))$ with inverse
$\pi_{\mathrm{lex}}$. -/
def lexInlEquivOfSubsingleton [Subsingleton G] :
    PseudoMVEquiv (UnitIntervalPseudoMV H u) (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) :=
  ⟨⟨⟨lexInlHom G, lexFstHom, lexFstHom_lexInlHom,
      fun y ↦ ext (LexLatticeProd.ext rfl (Subsingleton.elim (0 : G) y.val.snd))⟩,
    map_add (lexInlHom G)⟩, map_pNegL (lexInlHom G), map_pNegR (lexInlHom G)⟩

/-- Forward application of `lexInlEquivOfSubsingleton G` is `lexInlHom G`. -/
@[simp, grind =] lemma lexInlEquivOfSubsingleton_apply [Subsingleton G]
    (x : UnitIntervalPseudoMV H u) : lexInlEquivOfSubsingleton G x = lexInlHom G x := rfl

/-- Inverse application of `lexInlEquivOfSubsingleton G` is `lexFstHom`. -/
@[simp, grind =] lemma lexInlEquivOfSubsingleton_symm_apply [Subsingleton G]
    (y : UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) :
    (lexInlEquivOfSubsingleton G).symm y = lexFstHom y := rfl

/-- Definitional coercion of `lexInlEquivOfSubsingleton G` to `⇑(lexInlHom G)`. -/
lemma lexInlEquivOfSubsingleton_def [Subsingleton G] :
    ⇑(lexInlEquivOfSubsingleton (H := H) (u := u) G) = ⇑(lexInlHom G) := rfl

/-- The underlying `PseudoMVHom` of `lexInlEquivOfSubsingleton G` is `lexInlHom G`. -/
@[simp, grind =] lemma toPseudoMVHom_lexInlEquivOfSubsingleton [Subsingleton G] :
    (lexInlEquivOfSubsingleton (H := H) (u := u) G).toPseudoMVHom = lexInlHom G :=
  PseudoMVHom.ext fun _ ↦ rfl

/-- When `[Subsingleton G]`, `lexInlHom G` is bijective. -/
theorem lexInlHom_bijective_of_subsingleton [Subsingleton G] :
    Function.Bijective (lexInlHom (H := H) (u := u) G) := (lexInlEquivOfSubsingleton G).bijective

/-- Canonical isomorphism identifying the quotient unit interval of `LexLatticeProd H G` modulo
`(LexLatticeProd.fstHom H G : LexLatticeProd H G →+ H).ker` with `UnitIntervalPseudoMV H u`. -/
def lexQuotientKerFstEquiv :
    PseudoMVEquiv
      (UnitIntervalPseudoMV
        (LexLatticeProd H G ⧸ (LexLatticeProd.fstHom H G : LexLatticeProd H G →+ H).ker)
        (QuotientAddGroup.mk
          (s := (LexLatticeProd.fstHom H G : LexLatticeProd H G →+ H).ker) ⟨u, 0⟩))
      (UnitIntervalPseudoMV H u) :=
  mapEquiv (LexLatticeProd.quotientKerFstUnitalIso G u)

/-- Underlying group value of `lexQuotientKerFstEquiv q`. -/
@[simp, grind =] lemma val_lexQuotientKerFstEquiv_apply
    (q : UnitIntervalPseudoMV
      (LexLatticeProd H G ⧸ (LexLatticeProd.fstHom H G : LexLatticeProd H G →+ H).ker)
      (QuotientAddGroup.mk
        (s := (LexLatticeProd.fstHom H G : LexLatticeProd H G →+ H).ker) ⟨u, 0⟩)) :
    (lexQuotientKerFstEquiv q).val = LexLatticeProd.quotientKerFstUnitalIso G u q.val := rfl

/-- Underlying quotient value of `lexQuotientKerFstEquiv.symm x`. -/
@[simp, grind =] lemma val_lexQuotientKerFstEquiv_symm_apply (x : UnitIntervalPseudoMV H u) :
    (lexQuotientKerFstEquiv (G := G).symm x).val =
      ((⟨x.val, 0⟩ : LexLatticeProd H G) :
        LexLatticeProd H G ⧸ (LexLatticeProd.fstHom H G : LexLatticeProd H G →+ H).ker) := rfl

/-- Definitional unfolding of `lexQuotientKerFstEquiv`. -/
lemma lexQuotientKerFstEquiv_def :
    (lexQuotientKerFstEquiv (H := H) (G := G) (u := u)) =
      mapEquiv (LexLatticeProd.quotientKerFstUnitalIso G u) := rfl

/-- Composing `lexQuotientKerFstEquiv` with `quotientMkHom` recovers `lexFstHom`. -/
@[simp, grind =] theorem lexQuotientKerFstEquiv_comp_quotientMkHom :
    (lexQuotientKerFstEquiv (H := H) (G := G) (u := u)).toPseudoMVHom.comp
        (quotientMkHom (LexLatticeProd.fstHom H G : LexLatticeProd H G →+ H).ker) =
      lexFstHom := PseudoMVHom.ext fun _ ↦ ext rfl
end Morphisms

/-- Three-case characterization of elements of `UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩`
when `0 < u`. -/
theorem mem_unitInterval_lexLatticeProd_iff {H G : Type*} [AddGroup H] [LinearOrder H]
    [AddGroup G] [Lattice G] {u : H} (hu : 0 < u) (h : H) (g : G) :
    (∃ x : UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩, x.val = ⟨h, g⟩) ↔
      (h = 0 ∧ 0 ≤ g) ∨ (0 < h ∧ h < u) ∨ (h = u ∧ g ≤ 0) := by
  rw [← LexLatticeProd.mem_Icc_zero_mk_zero_iff hu h g]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨hx ▸ x.val_nonneg, hx ▸ x.val_le_unit⟩,
    fun ⟨h0, h1⟩ ↦ ⟨⟨⟨h, g⟩, h0, h1⟩, rfl⟩⟩
end UnitIntervalPseudoMV
end LexicographicUnitIntervals

section PerfectPredicatesAndBasicTheory
namespace PseudoMVAlgebra
section Predicates
variable {H : Type*} [AddGroup H] [LinearOrder H] [AddLeftMono H] [AddRightMono H]
  {u : H} [Fact (0 ≤ u)] {M : Type*} [PseudoMVAlgebra M]

/-- An *$(H, u)$-perfect decomposition* of a pseudo MV-algebra `M` is a family
`(P s)_{s ∈ UnitIntervalPseudoMV H u}` of pairwise disjoint nonempty subsets partitioning `M` that
is strictly order-separating (`s < t → x ∈ P s → y ∈ P t → x ≤ y`) and compatible with `pNegL`,
`pNegR`, and `+`. -/
def IsPerfectDecomposition (P : UnitIntervalPseudoMV H u → Set M) : Prop :=
  (∀ s, (P s).Nonempty) ∧ (∀ ⦃s t⦄, s ≠ t → Disjoint (P s) (P t)) ∧ (∀ x : M, ∃ s, x ∈ P s) ∧
    (∀ ⦃s t⦄, s < t → ∀ ⦃x⦄, x ∈ P s → ∀ ⦃y⦄, y ∈ P t → x ≤ y) ∧
    (∀ s, pNegL '' P s = P (pNegL s) ∧ pNegR '' P s = P (pNegR s)) ∧
    (∀ ⦃s t x y⦄, x ∈ P s → y ∈ P t → x + y ∈ P (s + t))

/-- Definitional `@[simp, grind =]` characterization of `IsPerfectDecomposition`. -/
@[simp, grind =] theorem isPerfectDecomposition_iff (P : UnitIntervalPseudoMV H u → Set M) :
    IsPerfectDecomposition P ↔
      (∀ s, (P s).Nonempty) ∧ (∀ ⦃s t⦄, s ≠ t → Disjoint (P s) (P t)) ∧ (∀ x : M, ∃ s, x ∈ P s) ∧
        (∀ ⦃s t⦄, s < t → ∀ ⦃x⦄, x ∈ P s → ∀ ⦃y⦄, y ∈ P t → x ≤ y) ∧
        (∀ s, pNegL '' P s = P (pNegL s) ∧ pNegR '' P s = P (pNegR s)) ∧
        (∀ ⦃s t x y⦄, x ∈ P s → y ∈ P t → x + y ∈ P (s + t)) := Iff.rfl

/-- A *strong central section* for an $(H, u)$-perfect decomposition `P` of `M` is an indexed
family `c : UnitIntervalPseudoMV H u → M` such that each `c t` lies in `P t` with
`universalUnitIntervalEquiv M (c t)` central in `UniversalGroup M`, `c` preserves defined partial
sums, and `c 1 = 1`. -/
def IsStrongPerfectSection (P : UnitIntervalPseudoMV H u → Set M)
    (c : UnitIntervalPseudoMV H u → M) : Prop :=
  (∀ t, c t ∈ P t ∧
      (universalUnitIntervalEquiv M (c t)).val ∈ AddSubgroup.center (UniversalGroup M)) ∧
    (∀ ⦃s t⦄, IsPartialAddDefined s t →
      IsPartialAddDefined (c s) (c t) ∧ c s + c t = c (s + t)) ∧ c 1 = 1

/-- Definitional `@[simp, grind =]` characterization of `IsStrongPerfectSection`. -/
@[simp, grind =] theorem isStrongPerfectSection_iff (P : UnitIntervalPseudoMV H u → Set M)
    (c : UnitIntervalPseudoMV H u → M) :
    IsStrongPerfectSection P c ↔
      (∀ t, c t ∈ P t ∧
          (universalUnitIntervalEquiv M (c t)).val ∈ AddSubgroup.center (UniversalGroup M)) ∧
        (∀ ⦃s t⦄, IsPartialAddDefined s t →
          IsPartialAddDefined (c s) (c t) ∧ c s + c t = c (s + t)) ∧ c 1 = 1 := Iff.rfl

variable (H u M) in
/-- A pseudo MV-algebra `M` is *$(H, u)$-perfect* if it admits an $(H, u)$-perfect decomposition
indexed by `UnitIntervalPseudoMV H u`. -/
def IsPerfect : Prop := ∃ P : UnitIntervalPseudoMV H u → Set M, IsPerfectDecomposition P

/-- Definitional equality for `IsPerfect H u M`. -/
lemma isPerfect_def :
    IsPerfect H u M = (∃ P : UnitIntervalPseudoMV H u → Set M, IsPerfectDecomposition P) := rfl

/-- Definitional `@[simp, grind =]` characterization of `IsPerfect H u M`. -/
@[simp, grind =] theorem isPerfect_iff :
    IsPerfect H u M ↔ ∃ P : UnitIntervalPseudoMV H u → Set M, IsPerfectDecomposition P := Iff.rfl

variable (H u M) in
/-- A pseudo MV-algebra `M` is *strongly $(H, u)$-perfect* if it admits an $(H, u)$-perfect
decomposition `P` together with a strong central section `c : UnitIntervalPseudoMV H u → M`. -/
def IsStronglyPerfect : Prop :=
  ∃ (P : UnitIntervalPseudoMV H u → Set M) (c : UnitIntervalPseudoMV H u → M),
    IsPerfectDecomposition P ∧ IsStrongPerfectSection P c

/-- Definitional equality for `IsStronglyPerfect H u M`. -/
lemma isStronglyPerfect_def :
    IsStronglyPerfect H u M =
      (∃ (P : UnitIntervalPseudoMV H u → Set M) (c : UnitIntervalPseudoMV H u → M),
        IsPerfectDecomposition P ∧ IsStrongPerfectSection P c) := rfl

/-- Definitional `@[simp, grind =]` characterization of `IsStronglyPerfect H u M`. -/
@[simp, grind =] theorem isStronglyPerfect_iff :
    IsStronglyPerfect H u M ↔
      ∃ (P : UnitIntervalPseudoMV H u → Set M) (c : UnitIntervalPseudoMV H u → M),
        IsPerfectDecomposition P ∧ IsStrongPerfectSection P c := Iff.rfl

/-- Every strongly $(H, u)$-perfect pseudo MV-algebra is $(H, u)$-perfect. -/
theorem IsStronglyPerfect.isPerfect (h : IsStronglyPerfect H u M) : IsPerfect H u M :=
  let ⟨P, _, hP, _⟩ := h; ⟨P, hP⟩

/-- Intrinsic characterization of centrality in `UniversalGroup M`:
`(universalUnitIntervalEquiv M d).val` lies in `AddSubgroup.center (UniversalGroup M)` iff `d`
commutes with every element of `M` under both `+` and `pCarry`. -/
theorem mem_center_universalGroup_iff (d : M) :
    (universalUnitIntervalEquiv M d).val ∈ AddSubgroup.center (UniversalGroup M) ↔
      ∀ x : M, d + x = x + d ∧ pCarry d x = pCarry x d := by
  let η := universalUnitIntervalEquiv M
  rw [UnitIntervalPseudoMV.mem_center_iff_comm_unitInterval (isStrongOrderUnit_universalUnit M)]
  refine ⟨fun hc x ↦ ?_, fun hd y ↦ ?_⟩
  · obtain ⟨hadd, hcar⟩ := hc (η x)
    rw [← map_add, ← map_add, (EquivLike.injective η).eq_iff] at hadd
    rw [← map_pCarry, ← map_pCarry, (EquivLike.injective η).eq_iff] at hcar
    exact ⟨hadd, hcar⟩
  · obtain ⟨hadd, hcar⟩ := hd (η.symm y)
    exact ⟨by rw [← η.apply_symm_apply y, ← map_add, ← map_add, hadd],
      by rw [← η.apply_symm_apply y, ← map_pCarry, ← map_pCarry, hcar]⟩

/-- Every strongly $(H, u)$-perfect pseudo MV-algebra is symmetric (`pNegL x = pNegR x`). -/
theorem IsStronglyPerfect.isSymmetricPseudoMV (h : IsStronglyPerfect H u M) :
    IsSymmetricPseudoMV M := by
  obtain ⟨_, c, _, hc⟩ := h
  have hc1_center : universalUnit M ∈ AddSubgroup.center (UniversalGroup M) := by
    have hm := (hc.1 1).2; rwa [hc.2.2, map_one, UnitIntervalPseudoMV.val_one] at hm
  exact (universalUnitIntervalEquiv M).isSymmetricPseudoMV_iff.mpr
    ((UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV
      (isStrongOrderUnit_universalUnit M)).mp hc1_center)

namespace IsPerfectDecomposition
variable {P : UnitIntervalPseudoMV H u → Set M}

/-- Membership in two fibers forces index equality. -/
theorem eq_of_mem (hP : IsPerfectDecomposition P) {s t : UnitIntervalPseudoMV H u} {x : M}
    (hs : x ∈ P s) (ht : x ∈ P t) : s = t := by
  by_contra hne; exact Set.disjoint_left.mp (hP.2.1 hne) hs ht

/-- `x ∈ P s` implies `pNegL x ∈ P (pNegL s)`. -/
theorem pNegL_mem (hP : IsPerfectDecomposition P) {s : UnitIntervalPseudoMV H u} {x : M}
    (hx : x ∈ P s) : pNegL x ∈ P (pNegL s) :=
  (hP.2.2.2.2.1 s).1 ▸ Set.mem_image_of_mem pNegL hx

/-- `x ∈ P s` implies `pNegR x ∈ P (pNegR s)`. -/
theorem pNegR_mem (hP : IsPerfectDecomposition P) {s : UnitIntervalPseudoMV H u} {x : M}
    (hx : x ∈ P s) : pNegR x ∈ P (pNegR s) :=
  (hP.2.2.2.2.1 s).2 ▸ Set.mem_image_of_mem pNegR hx

/-- Index projection homomorphism $\pi : M \to \Gamma(H, u)$ assigning to each `x : M` the unique
index `s` with `x ∈ P s`. -/
noncomputable def projHom (hP : IsPerfectDecomposition P) :
    PseudoMVHom M (UnitIntervalPseudoMV H u) :=
  let idx (x : M) : UnitIntervalPseudoMV H u := Classical.choose (hP.2.2.1 x)
  have hmem : ∀ x : M, x ∈ P (idx x) := fun x ↦ Classical.choose_spec (hP.2.2.1 x)
  have heq : ∀ (x : M) (s : UnitIntervalPseudoMV H u), idx x = s ↔ x ∈ P s := fun x s ↦
    ⟨fun h ↦ h ▸ hmem x, fun hs ↦ hP.eq_of_mem (hmem x) hs⟩
  have hadd : ∀ x y : M, idx (x + y) = idx x + idx y := fun x y ↦
    (heq _ _).mpr (hP.2.2.2.2.2 (hmem x) (hmem y))
  have hzero : idx 0 = 0 := by
    obtain ⟨z, hz⟩ := hP.1 0; have h0z := hadd 0 z
    rw [zero_add, (heq z 0).mpr hz, add_zero] at h0z; exact h0z.symm
  PseudoMVHom.ofMapPNegL ⟨⟨idx, hzero⟩, hadd⟩ fun x ↦ (heq _ _).mpr (hP.pNegL_mem (hmem x))

/-- Definitional unfolding of `hP.projHom x` as the chosen fiber index for `x`. -/
lemma projHom_def (hP : IsPerfectDecomposition P) (x : M) :
    hP.projHom x = Classical.choose (hP.2.2.1 x) := rfl

/-- Every `x : M` belongs to `P (hP.projHom x)`. -/
theorem mem_projHom (hP : IsPerfectDecomposition P) (x : M) : x ∈ P (hP.projHom x) :=
  Classical.choose_spec (hP.2.2.1 x)

/-- Characterization of `hP.projHom`: `hP.projHom x = s ↔ x ∈ P s`. -/
@[simp] theorem projHom_eq_iff (hP : IsPerfectDecomposition P) {x : M}
    {s : UnitIntervalPseudoMV H u} : hP.projHom x = s ↔ x ∈ P s :=
  ⟨fun h ↦ h ▸ hP.mem_projHom x, fun hs ↦ hP.eq_of_mem (hP.mem_projHom x) hs⟩

/-- `hP.projHom` is surjective onto `UnitIntervalPseudoMV H u`. -/
theorem projHom_surjective (hP : IsPerfectDecomposition P) : Function.Surjective hP.projHom :=
  fun s ↦ let ⟨x, hx⟩ := hP.1 s; ⟨x, (hP.projHom_eq_iff).mpr hx⟩

/-- Strict inequality `hP.projHom x < hP.projHom y` implies `x ≤ y` in `M`. -/
theorem le_of_projHom_lt (hP : IsPerfectDecomposition P) {x y : M}
    (hlt : hP.projHom x < hP.projHom y) : x ≤ y :=
  hP.2.2.2.1 hlt (hP.mem_projHom x) (hP.mem_projHom y)
end IsPerfectDecomposition

/-- Preimage fibers `s ↦ {x : M | π x = s}` of any surjective `PseudoMVHom` satisfying
`π x < π y → x ≤ y` form an $(H, u)$-perfect decomposition of `M`. -/
theorem isPerfectDecomposition_preimage_of_surjective
    {π : PseudoMVHom M (UnitIntervalPseudoMV H u)} (hsurj : Function.Surjective π)
    (hle : ∀ ⦃x y : M⦄, π x < π y → x ≤ y) :
    IsPerfectDecomposition (fun s : UnitIntervalPseudoMV H u ↦ {x : M | π x = s}) :=
  ⟨fun s ↦ hsurj s,
   fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hxs hxt ↦ hne (hxs.symm.trans hxt),
   fun x ↦ ⟨π x, rfl⟩,
   fun _ _ hst _ hx _ hy ↦ hle (hx.trans_lt (hst.trans_eq hy.symm)),
   fun s ↦
     ⟨Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (map_pNegL π x).trans (congrArg pNegL hx),
        fun hy ↦ ⟨pNegR y, (map_pNegR π y).trans ((congrArg pNegR hy).trans (pNegR_pNegL_eq s)),
          pNegL_pNegR_eq y⟩⟩,
      Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (map_pNegR π x).trans (congrArg pNegR hx),
        fun hy ↦ ⟨pNegL y, (map_pNegL π y).trans ((congrArg pNegL hy).trans (pNegL_pNegR_eq s)),
          pNegR_pNegL_eq y⟩⟩⟩,
   fun {_ _ x y} hx hy ↦ (map_add π x y).trans (congrArg₂ (· + ·) hx hy)⟩

/-- Homomorphic characterization of $(H, u)$-perfectness: `IsPerfect H u M` holds if and only if
there exists a surjective `π : PseudoMVHom M (UnitIntervalPseudoMV H u)` such that
`π x < π y → x ≤ y`. -/
theorem isPerfect_iff_exists_surjective_hom :
    IsPerfect H u M ↔
      ∃ π : PseudoMVHom M (UnitIntervalPseudoMV H u),
        Function.Surjective π ∧ ∀ ⦃x y : M⦄, π x < π y → x ≤ y :=
  ⟨fun ⟨_, hP⟩ ↦ ⟨hP.projHom, hP.projHom_surjective, fun _ _ ↦ hP.le_of_projHom_lt⟩,
   fun ⟨_, hsurj, hle⟩ ↦ ⟨_, isPerfectDecomposition_preimage_of_surjective hsurj hle⟩⟩

namespace IsStrongPerfectSection
variable {P : UnitIntervalPseudoMV H u → Set M} {c : UnitIntervalPseudoMV H u → M}

/-- Every strong central section `c` maps `0` to `0`. -/
theorem map_zero (hc : IsStrongPerfectSection P c) : c 0 = 0 := by
  have hdef := (hc.2.1 (isPartialAddDefined_zero_left (1 : UnitIntervalPseudoMV H u))).1
  rw [hc.2.2, isPartialAddDefined_iff_le_pNegL, pNegL_one_eq_zero] at hdef
  exact le_antisymm hdef (zero_le _)

/-- Every strong central section `c` is monotone (`s ≤ t → c s ≤ c t`). -/
theorem monotone (hc : IsStrongPerfectSection P c) : Monotone c := by
  intro s t hst; have hst_val : s.val ≤ t.val := UnitIntervalPseudoMV.le_def.mp hst
  let r : UnitIntervalPseudoMV H u :=
    ⟨-s.val + t.val, by simpa [neg_add_cancel] using add_le_add_right hst_val (-s.val),
     (add_le_of_nonpos_left (neg_nonpos.mpr s.val_nonneg)).trans t.val_le_unit⟩
  have hsr_eq : s.val + r.val = t.val := add_neg_cancel_left s.val t.val
  have hdef : IsPartialAddDefined s r :=
    (UnitIntervalPseudoMV.isPartialAddDefined_iff_add_le s r).mpr (hsr_eq.trans_le t.val_le_unit)
  have hsum : s + r = t := UnitIntervalPseudoMV.ext <| by
    rw [UnitIntervalPseudoMV.val_add_of_isPartialAddDefined hdef, hsr_eq]
  rw [← hsum, ← (hc.2.1 hdef).2]; exact le_add_right (c s) (c r)

/-- Every strong central section `c` preserves `pNegR` (`c (pNegR s) = pNegR (c s)`). -/
theorem map_pNegR (hc : IsStrongPerfectSection P c) (s : UnitIntervalPseudoMV H u) :
    c (pNegR s) = pNegR (c s) := by
  have hdef_s : IsPartialAddDefined s (pNegR s) := isPartialAddDefined_pNegR_right s
  have hsum : c s + c (pNegR s) = 1 := by rw [(hc.2.1 hdef_s).2, add_pNegR_self, hc.2.2]
  have hrec := pMul_pNegR_add_of_isPartialAddDefined (hc.2.1 hdef_s).1
  rw [hsum, pMul_one] at hrec; exact hrec.symm

/-- Every strong central section `c` preserves truncated addition (`c (s + t) = c s + c t`). -/
theorem map_add (hc : IsStrongPerfectSection P c) (s t : UnitIntervalPseudoMV H u) :
    c (s + t) = c s + c t := by
  rcases le_total (s.val + t.val) u with hle | hge
  · exact ((hc.2.1 ((UnitIntervalPseudoMV.isPartialAddDefined_iff_add_le s t).mpr hle)).2).symm
  · have hst1 : s + t = 1 := UnitIntervalPseudoMV.ext <| by
      rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_one]; exact inf_eq_right.mpr hge
    have hneg_le : pNegR s ≤ t := by
      rw [UnitIntervalPseudoMV.le_def, UnitIntervalPseudoMV.val_pNegR]
      simpa [neg_add_cancel_left] using add_le_add_right hge (-s.val)
    have hc_le : pNegR (c s) ≤ c t := hc.map_pNegR s ▸ hc.monotone hneg_le
    rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, pNegL_pNegR_eq] at hc_le
    rw [hst1, hc.2.2, hc_le]

/-- Every strong central section `c : UnitIntervalPseudoMV H u → M` upgrades to a bundled
`PseudoMVHom (UnitIntervalPseudoMV H u) M`. -/
def sectionHom (hc : IsStrongPerfectSection P c) : PseudoMVHom (UnitIntervalPseudoMV H u) M :=
  PseudoMVHom.ofMapPNegR ⟨⟨c, hc.map_zero⟩, hc.map_add⟩ hc.map_pNegR

/-- Pointwise evaluation of `hc.sectionHom`. -/
@[simp, grind =] lemma sectionHom_apply (hc : IsStrongPerfectSection P c)
    (t : UnitIntervalPseudoMV H u) : hc.sectionHom t = c t := rfl

/-- The underlying function of `hc.sectionHom` is `c`. -/
lemma sectionHom_def (hc : IsStrongPerfectSection P c) : ⇑hc.sectionHom = c := rfl

/-- `hP.projHom` is a left inverse to `hc.sectionHom`. -/
@[simp, grind =] theorem projHom_comp_sectionHom (hP : IsPerfectDecomposition P)
    (hc : IsStrongPerfectSection P c) :
    hP.projHom.comp hc.sectionHom = PseudoMVHom.id (UnitIntervalPseudoMV H u) :=
  PseudoMVHom.ext fun t ↦ (hP.projHom_eq_iff).mpr (hc.1 t).1
end IsStrongPerfectSection
end Predicates
end PseudoMVAlgebra

private lemma isPerfect_of_equiv {H : Type*} [AddGroup H] [LinearOrder H]
    [AddLeftMono H] [AddRightMono H] {u : H} [Fact (0 ≤ u)] {M N : Type*}
    [PseudoMVAlgebra M] [PseudoMVAlgebra N] (φ : PseudoMVEquiv M N)
    (hM : PseudoMVAlgebra.IsPerfect H u M) : PseudoMVAlgebra.IsPerfect H u N := by
  rw [PseudoMVAlgebra.isPerfect_iff_exists_surjective_hom] at hM ⊢
  obtain ⟨π, hsurj, hle⟩ := hM
  exact ⟨π.comp φ.symm.toPseudoMVHom, hsurj.comp φ.symm.surjective,
    fun _ _ hlt ↦ (φ.symm.map_le_map_iff).mp (hle hlt)⟩

/-- $(H, u)$-perfectness is invariant under isomorphisms of pseudo MV-algebras. -/
theorem PseudoMVEquiv.isPerfect_iff {H : Type*} [AddGroup H] [LinearOrder H]
    [AddLeftMono H] [AddRightMono H] {u : H} [Fact (0 ≤ u)] {M N : Type*}
    [PseudoMVAlgebra M] [PseudoMVAlgebra N] (e : PseudoMVEquiv M N) :
    PseudoMVAlgebra.IsPerfect H u M ↔ PseudoMVAlgebra.IsPerfect H u N :=
  ⟨isPerfect_of_equiv e, isPerfect_of_equiv e.symm⟩

private lemma isStronglyPerfect_of_equiv {H : Type*} [AddGroup H] [LinearOrder H]
    [AddLeftMono H] [AddRightMono H] {u : H} [Fact (0 ≤ u)] {M N : Type*}
    [PseudoMVAlgebra M] [PseudoMVAlgebra N] (φ : PseudoMVEquiv M N)
    (hM : PseudoMVAlgebra.IsStronglyPerfect H u M) :
    PseudoMVAlgebra.IsStronglyPerfect H u N := by
  obtain ⟨P, c, hP, hc⟩ := hM
  let πN : PseudoMVHom N (UnitIntervalPseudoMV H u) := hP.projHom.comp φ.symm.toPseudoMVHom
  have hPN : PseudoMVAlgebra.IsPerfectDecomposition (fun s ↦ {y : N | πN y = s}) :=
    PseudoMVAlgebra.isPerfectDecomposition_preimage_of_surjective
      (hP.projHom_surjective.comp φ.symm.surjective)
      (fun _ _ hlt ↦ (φ.symm.map_le_map_iff).mp (hP.le_of_projHom_lt hlt))
  refine ⟨fun s ↦ {y : N | πN y = s}, fun t ↦ φ (c t), hPN, ⟨fun t ↦ ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · change hP.projHom (φ.symm (φ (c t))) = t
    rw [φ.symm_apply_apply]; exact (hP.projHom_eq_iff).mpr (hc.1 t).1
  · rw [PseudoMVAlgebra.mem_center_universalGroup_iff]; intro y
    obtain ⟨hadd, hcar⟩ := (PseudoMVAlgebra.mem_center_universalGroup_iff (c t)).mp
      (hc.1 t).2 (φ.symm y)
    exact ⟨by rw [← φ.apply_symm_apply y, ← map_add, ← map_add, hadd],
      by rw [← φ.apply_symm_apply y, ← map_pCarry, ← map_pCarry, hcar]⟩
  · intro s t hst
    exact ⟨(φ.isPartialAddDefined_map_iff _ _).mpr (hc.2.1 hst).1,
      by rw [← map_add, (hc.2.1 hst).2]⟩
  · dsimp only; rw [hc.2.2, map_one]

/-- Strong $(H, u)$-perfectness is invariant under isomorphisms of pseudo MV-algebras. -/
theorem PseudoMVEquiv.isStronglyPerfect_iff {H : Type*} [AddGroup H] [LinearOrder H]
    [AddLeftMono H] [AddRightMono H] {u : H} [Fact (0 ≤ u)] {M N : Type*}
    [PseudoMVAlgebra M] [PseudoMVAlgebra N] (e : PseudoMVEquiv M N) :
    PseudoMVAlgebra.IsStronglyPerfect H u M ↔ PseudoMVAlgebra.IsStronglyPerfect H u N :=
  ⟨isStronglyPerfect_of_equiv e, isStronglyPerfect_of_equiv e.symm⟩
end PerfectPredicatesAndBasicTheory

section StronglyPerfectRepresentation
/-- Over any linearly ordered commutative $\ell$-group `(H, u)` (`0 ≤ u`) and additive $\ell$-group
`G`, `UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩` is strongly `(H, u)`-perfect. -/
theorem UnitIntervalPseudoMV.isStronglyPerfect_lexLatticeProd {H G : Type*}
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] {u : H} [Fact (0 ≤ u)]
    [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G] :
    PseudoMVAlgebra.IsStronglyPerfect H u (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) := by
  let L := UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩
  have hP : PseudoMVAlgebra.IsPerfectDecomposition (fun s ↦ {x : L | lexFstHom x = s}) :=
    PseudoMVAlgebra.isPerfectDecomposition_preimage_of_surjective lexFstHom_surjective
      (fun _ _ hlt ↦ LexLatticeProd.le_iff.mpr <| Or.inl <|
        lt_of_le_not_ge (UnitIntervalPseudoMV.le_def.mp hlt.le)
          (fun hge ↦ hlt.not_ge (UnitIntervalPseudoMV.le_def.mpr hge)))
  refine ⟨fun s ↦ {x : L | lexFstHom x = s}, lexInlHom G, hP,
    ⟨fun t ↦ ⟨lexFstHom_lexInlHom t, ?_⟩, fun s t hst ↦ ?_, map_one (lexInlHom G)⟩⟩
  · rw [PseudoMVAlgebra.mem_center_universalGroup_iff]; intro x
    have hcomm : (lexInlHom G t).val + x.val = x.val + (lexInlHom G t).val :=
      (AddSubgroup.mem_center_iff.mp (LexLatticeProd.inl_mem_center t.val) x.val).symm
    refine ⟨ext (by rw [val_add, val_add, hcomm]), ext ?_⟩
    rw [val_pCarry, val_pCarry, add_assoc (-(⟨u, 0⟩ : LexLatticeProd H G)),
      add_assoc (-(⟨u, 0⟩ : LexLatticeProd H G)), hcomm]
  · exact ⟨hst.map (lexInlHom G), (map_add (lexInlHom G) s t).symm⟩

/-- Over any linearly ordered commutative $\ell$-group `(H, u)` (`0 ≤ u`) and additive $\ell$-group
`G`, `UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩` is `(H, u)`-perfect. -/
theorem UnitIntervalPseudoMV.isPerfect_lexLatticeProd {H G : Type*}
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] {u : H} [Fact (0 ≤ u)]
    [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G] :
    PseudoMVAlgebra.IsPerfect H u (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) :=
  UnitIntervalPseudoMV.isStronglyPerfect_lexLatticeProd.isPerfect

namespace PseudoMVAlgebra
section ConverseHelpers
universe u

private lemma center_of_map_unitInterval {H K : Type u}
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [AddGroup K] [Lattice K]
    {u : H} {v : K} (hu : Order.IsStrongOrderUnit u) (f : UnitalLatticeAddMonoidHom H K u v)
    (hc : ∀ t : UnitIntervalPseudoMV H u, f t.val ∈ AddSubgroup.center K) (a : H) :
    f a ∈ AddSubgroup.center K := by
  have hcone : ∀ {p : H}, 0 ≤ p → f p ∈ AddSubgroup.center K := fun {p} hp ↦ by
    obtain ⟨l, rfl⟩ := UnitIntervalPseudoMV.exists_list_map_val_sum_eq hu hp; clear hp
    induction l with
    | nil => simp [(AddSubgroup.center K).zero_mem]
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, map_add]
      exact (AddSubgroup.center K).add_mem (hc t) ih
  rw [← posPart_sub_negPart a, map_sub]
  exact (AddSubgroup.center K).sub_mem (hcone (posPart_nonneg a)) (hcone (negPart_nonneg a))

private lemma le_val_sum_of_mem {K : Type u} [AddGroup K] [Lattice K]
    [AddLeftMono K] [AddRightMono K] {v : K} {x : UnitIntervalPseudoMV K v} :
    ∀ {l : List (UnitIntervalPseudoMV K v)}, x ∈ l → x.val ≤ (l.map UnitIntervalPseudoMV.val).sum
  | [], hx => by simp at hx
  | y :: ys, hx => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_add_of_nonneg_right (List.sum_nonneg fun z hz ↦ by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.val_nonneg)
    · exact (le_val_sum_of_mem hmem).trans (le_add_of_nonneg_left y.val_nonneg)

variable {H : Type u} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [Nontrivial H]
  {u : H} [Fact (0 ≤ u)]

private lemma ker_nonneg_le_lift_section {K : Type u} [AddGroup K] [Lattice K]
    [AddLeftMono K] [AddRightMono K] {v : K} [Fact (0 ≤ v)]
    (hu : Order.IsStrongOrderUnit u) (hv : Order.IsStrongOrderUnit v)
    (πK : PseudoMVHom (UnitIntervalPseudoMV K v) (UnitIntervalPseudoMV H u))
    (cK : PseudoMVHom (UnitIntervalPseudoMV H u) (UnitIntervalPseudoMV K v))
    (hsec : πK.comp cK = PseudoMVHom.id (UnitIntervalPseudoMV H u))
    (hle_sep : ∀ ⦃x y : UnitIntervalPseudoMV K v⦄, πK x < πK y → x ≤ y)
    {a : H} (ha : 0 < a) {k : K}
    (hk_ker : k ∈ ((UnitIntervalPseudoMV.liftUnitalHom hv πK).toLatticeAddMonoidHom : K →+ H).ker)
    (hk0 : 0 ≤ k) : k ≤ UnitIntervalPseudoMV.liftUnitalHom hu cK a := by
  set πHat := UnitIntervalPseudoMV.liftUnitalHom hv πK
  set cHat := UnitIntervalPseudoMV.liftUnitalHom hu cK
  set I := (πHat.toLatticeAddMonoidHom : K →+ H).ker
  have hau_pos : 0 < a ⊓ u := lt_inf_iff.mpr ⟨ha, hu.pos⟩
  have h01 : (0 : UnitIntervalPseudoMV H u) < 1 :=
    lt_of_le_of_ne (zero_le 1) fun h ↦ hu.pos.ne (congrArg UnitIntervalPseudoMV.val h)
  let s₀ : UnitIntervalPseudoMV H u := ⟨a ⊓ u, hau_pos.le, inf_le_right⟩
  have hs₀_pos : (0 : UnitIntervalPseudoMV H u) < s₀ :=
    lt_of_le_of_ne (zero_le s₀) fun h ↦ hau_pos.ne (congrArg UnitIntervalPseudoMV.val h)
  have hπK_zero : ∀ {x : UnitIntervalPseudoMV K v}, x.val ∈ I → πK x = 0 := fun {x} hx ↦
    UnitIntervalPseudoMV.ext ((UnitIntervalPseudoMV.liftUnitalHom_val hv πK x).symm.trans hx)
  have hadd_le_v : ∀ {x z : UnitIntervalPseudoMV K v},
      x.val ∈ I → z.val ∈ I → x.val + z.val ≤ v := fun {x z} hx hz ↦ by
    have hxz : x ≤ pNegL z := hle_sep <| by
      rw [hπK_zero hx, map_pNegL, hπK_zero hz, pNegL_zero]; exact h01
    rwa [UnitIntervalPseudoMV.le_def, UnitIntervalPseudoMV.val_pNegL, le_sub_iff_add_le] at hxz
  obtain ⟨l, rfl⟩ := UnitIntervalPseudoMV.exists_list_map_val_sum_eq hv hk0
  have hl_mem : ∀ y ∈ l, y.val ∈ I := fun y hy ↦
    AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le
      y.val_nonneg (le_val_sum_of_mem hy) hk_ker
  have hsum : ∀ {ys : List (UnitIntervalPseudoMV K v)}, (∀ y ∈ ys, y.val ∈ I) →
      ∃ z : UnitIntervalPseudoMV K v,
        z.val = (ys.map UnitIntervalPseudoMV.val).sum ∧ z.val ∈ I := by
    intro ys hys; induction ys with
    | nil => exact ⟨0, rfl, I.zero_mem⟩
    | cons x xs ih =>
      obtain ⟨z, hz_eq, hzI⟩ := ih fun y hy ↦ hys y (List.mem_cons_of_mem x hy)
      have hxI : x.val ∈ I := hys x List.mem_cons_self
      refine ⟨⟨x.val + z.val, add_nonneg x.val_nonneg z.val_nonneg, hadd_le_v hxI hzI⟩,
        ?_, I.add_mem hxI hzI⟩
      dsimp only; rw [List.map_cons, List.sum_cons, hz_eq]
  obtain ⟨z, hz_eq, hzI⟩ := hsum hl_mem
  have hπ_cs₀ : πK (cK s₀) = s₀ := DFunLike.congr_fun hsec s₀
  have hz_le_cs₀ : z ≤ cK s₀ := hle_sep (by rw [hπK_zero hzI, hπ_cs₀]; exact hs₀_pos)
  calc (l.map UnitIntervalPseudoMV.val).sum = z.val := hz_eq.symm
    _ ≤ (cK s₀).val := UnitIntervalPseudoMV.le_def.mp hz_le_cs₀
    _ = cHat s₀.val := (UnitIntervalPseudoMV.liftUnitalHom_val hu cK s₀).symm
    _ ≤ cHat a := OrderHomClass.mono cHat inf_le_left

/-- **Lexicographic Representation Theorem for Strongly $(H, u)$-Perfect Pseudo MV-Algebras**:
over a nontrivial linearly ordered commutative unital $\ell$-group `(H, u)` with strong order unit
`u`, a pseudo MV-algebra `M : Type u` is strongly $(H, u)$-perfect if and only if there exists an
additive $\ell$-group `G : Type u` such that `M` is isomorphic to
`UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩`. -/
theorem isStronglyPerfect_iff_exists_lexLatticeProd_equiv {M : Type u} [PseudoMVAlgebra M]
    (hu : Order.IsStrongOrderUnit u) :
    IsStronglyPerfect H u M ↔
      ∃ (G : Type u) (_ : AddGroup G) (_ : Lattice G) (_ : AddLeftMono G) (_ : AddRightMono G),
        Nonempty (PseudoMVEquiv M (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩)) := by
  refine ⟨fun ⟨P, c, hP, hc⟩ ↦ ?_, fun ⟨G, _, _, _, _, ⟨e⟩⟩ ↦
    (e.isStronglyPerfect_iff).mpr UnitIntervalPseudoMV.isStronglyPerfect_lexLatticeProd⟩
  let K := UniversalGroup M; let v := universalUnit M
  have hv : Order.IsStrongOrderUnit v := isStrongOrderUnit_universalUnit M
  let η := universalUnitIntervalEquiv M
  let πK : PseudoMVHom (UnitIntervalPseudoMV K v) (UnitIntervalPseudoMV H u) :=
    hP.projHom.comp η.symm.toPseudoMVHom
  let cK : PseudoMVHom (UnitIntervalPseudoMV H u) (UnitIntervalPseudoMV K v) :=
    η.toPseudoMVHom.comp hc.sectionHom
  have hsec : πK.comp cK = PseudoMVHom.id (UnitIntervalPseudoMV H u) :=
    PseudoMVHom.ext fun t ↦ by
      dsimp only [πK, cK, PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply,
        PseudoMVHom.id_apply]; rw [η.symm_apply_apply]
      exact DFunLike.congr_fun (IsStrongPerfectSection.projHom_comp_sectionHom hP hc) t
  have hle_sep : ∀ ⦃x y : UnitIntervalPseudoMV K v⦄, πK x < πK y → x ≤ y := fun _ _ hlt ↦
    (η.symm.map_le_map_iff).mp (hP.le_of_projHom_lt hlt)
  let πHat : UnitalLatticeAddMonoidHom K H v u := UnitIntervalPseudoMV.liftUnitalHom hv πK
  let cHat : UnitalLatticeAddMonoidHom H K u v := UnitIntervalPseudoMV.liftUnitalHom hu cK
  have hπc_id : πHat.comp cHat = UnitalLatticeAddMonoidHom.id H u :=
    UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom hu <| by
      rw [UnitIntervalPseudoMV.mapHom_comp, UnitIntervalPseudoMV.mapHom_liftUnitalHom,
        UnitIntervalPseudoMV.mapHom_liftUnitalHom, hsec, UnitIntervalPseudoMV.mapHom_id]
  have hπc : ∀ a : H, πHat (cHat a) = a := fun a ↦ DFunLike.congr_fun hπc_id a
  have hcHat_center : ∀ a : H, cHat a ∈ AddSubgroup.center K :=
    center_of_map_unitInterval hu cHat fun t ↦ by
      rw [UnitIntervalPseudoMV.liftUnitalHom_val hu cK t]; exact (hc.1 t).2
  let I : AddSubgroup K := (πHat.toLatticeAddMonoidHom : K →+ H).ker
  let G : Type u := ↥I
  let fwdFn (p : LexLatticeProd H G) : K := cHat p.fst + (p.snd : K)
  let invFn (k : K) : LexLatticeProd H G :=
    ⟨πHat k, ⟨-cHat (πHat k) + k, by
      rw [AddMonoidHom.mem_ker]; change πHat (-cHat (πHat k) + k) = 0
      rw [map_add, map_neg, hπc, neg_add_cancel]⟩⟩
  have hleft : ∀ p : LexLatticeProd H G, invFn (fwdFn p) = p := fun p ↦ by
    have hfst : πHat (cHat p.fst + (p.snd : K)) = p.fst := by
      have hg0 : πHat (p.snd : K) = 0 := p.snd.property; rw [map_add, hπc, hg0, add_zero]
    refine LexLatticeProd.ext hfst (Subtype.ext ?_)
    dsimp only [invFn, fwdFn]; rw [hfst, neg_add_cancel_left]
  have hright : ∀ k : K, fwdFn (invFn k) = k := fun k ↦ add_neg_cancel_left (cHat (πHat k)) k
  have hmap_add : ∀ p q : LexLatticeProd H G, fwdFn (p + q) = fwdFn p + fwdFn q := fun p q ↦ by
    change cHat (p.fst + q.fst) + ((p.snd : K) + (q.snd : K)) =
      (cHat p.fst + (p.snd : K)) + (cHat q.fst + (q.snd : K))
    have hcomm : cHat q.fst + (p.snd : K) = (p.snd : K) + cHat q.fst :=
      (AddSubgroup.mem_center_iff.mp (hcHat_center q.fst) (p.snd : K)).symm
    rw [map_add, add_assoc (cHat p.fst) (cHat q.fst), ← add_assoc (cHat q.fst), hcomm,
      add_assoc (p.snd : K), ← add_assoc (cHat p.fst)]
  have hnonneg_iff : ∀ r : LexLatticeProd H G, 0 ≤ fwdFn r ↔ 0 ≤ r := fun r ↦ by
    rcases lt_trichotomy 0 r.fst with hpos | heq | hneg
    · refine ⟨fun _ ↦ LexLatticeProd.le_iff.mpr (Or.inl hpos), fun _ ↦ ?_⟩
      have habs_le : |(r.snd : K)| ≤ cHat r.fst := ker_nonneg_le_lift_section hu hv πK cK hsec
        hle_sep hpos (AddSubgroup.IsConvexLatticeSubgroup.abs_mem r.snd.property) (abs_nonneg _)
      simpa [fwdFn, neg_add_cancel] using
        add_le_add_left ((neg_le_abs _).trans habs_le) (r.snd : K)
    · rw [LexLatticeProd.le_iff]
      dsimp only [fwdFn, LexLatticeProd.zero_fst, LexLatticeProd.zero_snd]
      rw [heq.symm, map_zero, zero_add]
      exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩,
        fun | Or.inl hlt => absurd hlt (lt_irrefl 0) | Or.inr ⟨_, hg⟩ => hg⟩
    · refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · have hm := OrderHomClass.mono πHat h0; have hg0 : πHat (r.snd : K) = 0 := r.snd.property
        rw [map_zero, map_add, hπc, hg0, add_zero] at hm; exact absurd hm (not_le_of_gt hneg)
      · exact (LexLatticeProd.le_iff.mp h0).elim (fun hlt ↦ absurd hlt (not_lt_of_gt hneg))
          fun ⟨he0, _⟩ ↦ absurd he0.symm hneg.ne
  let addEqv : LexLatticeProd H G ≃+ K := ⟨⟨fwdFn, invFn, hleft, hright⟩, hmap_add⟩
  let isoGrp : UnitalOrderAddMonoidIso (LexLatticeProd H G) K ⟨u, 0⟩ v :=
    { toOrderAddMonoidIso :=
        { toAddEquiv := addEqv
          map_le_map_iff' {p q} := by
            change addEqv p ≤ addEqv q ↔ p ≤ q
            have h1 : addEqv p ≤ addEqv q ↔ 0 ≤ -addEqv p + addEqv q :=
              ⟨fun h ↦ by simpa [neg_add_cancel] using add_le_add_right h (-addEqv p),
               fun h ↦ by simpa [add_neg_cancel_left] using add_le_add_right h (addEqv p)⟩
            have h2 : p ≤ q ↔ 0 ≤ -p + q :=
              ⟨fun h ↦ by simpa [neg_add_cancel] using add_le_add_right h (-p),
               fun h ↦ by simpa [add_neg_cancel_left] using add_le_add_right h p⟩
            rw [h1, h2, ← map_neg addEqv, ← map_add addEqv]; exact hnonneg_iff (-p + q) }
      map_unit' := by change cHat u + (0 : K) = v; rw [add_zero, cHat.map_unit] }
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨η.trans (UnitIntervalPseudoMV.mapEquiv isoGrp.symm)⟩⟩
end ConverseHelpers
end PseudoMVAlgebra
end StronglyPerfectRepresentation

section NontrivialWitnesses
namespace PseudoMVAlgebra

/-- `UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialLexIntInt :
    Nontrivial (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) :=
  (UnitIntervalPseudoMV.nontrivial_iff
    (LexLatticeProd.isStrongOrderUnit_mk_of_pos Order.isStrongOrderUnit_one_int
      Int.zero_lt_one (0 : ℤ))).mp
    ⟨⟨0, ⟨1, 0⟩, fun h ↦ absurd (congrArg LexLatticeProd.fst h) (by decide)⟩⟩

/-- Positive witness: `UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩` is strongly
`(\mathbb{Z}, 1)`-perfect. -/
theorem isStronglyPerfect_int_one_lexLatticeProd :
    IsStronglyPerfect ℤ 1 (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) :=
  UnitIntervalPseudoMV.isStronglyPerfect_lexLatticeProd

/-- Positive witness: `UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩` is
`(\mathbb{Z}, 1)`-perfect. -/
theorem isPerfect_int_one_lexLatticeProd :
    IsPerfect ℤ 1 (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) :=
  isStronglyPerfect_int_one_lexLatticeProd.isPerfect

/-- Separation witness: `TwistChang` is `(\mathbb{Z}, 1)`-perfect via its lower/upper rank
projection onto `UnitIntervalPseudoMV ℤ 1`. -/
theorem TwistChang.isPerfect_int_one : IsPerfect ℤ 1 TwistChang := by
  let rankFn : TwistChang → UnitIntervalPseudoMV ℤ 1
    | .lower _ _ => 0
    | .upper _ _ => 1
  let rankHom : PseudoMVHom TwistChang (UnitIntervalPseudoMV ℤ 1) :=
    PseudoMVHom.ofMapPNegL ⟨⟨rankFn, rfl⟩, fun x y ↦ by cases x <;> cases y <;> rfl⟩
      fun x ↦ by cases x <;> rfl
  refine isPerfect_iff_exists_surjective_hom.mpr ⟨rankHom, fun s ↦ ?_, fun x y hlt ↦ ?_⟩
  · have hs0 := s.val_nonneg; have hs1 := s.val_le_unit
    have hcases : s.val = 0 ∨ s.val = 1 := by omega
    rcases hcases with h0 | h1
    exacts [⟨0, UnitIntervalPseudoMV.ext h0.symm⟩, ⟨1, UnitIntervalPseudoMV.ext h1.symm⟩]
  · have hlt_val : (rankHom x).val < (rankHom y).val :=
      lt_of_le_not_ge (UnitIntervalPseudoMV.le_def.mp hlt.le)
        (mt UnitIntervalPseudoMV.le_def.mpr hlt.not_ge)
    cases x <;> cases y
    · exact absurd hlt_val (lt_irrefl _)
    · rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one]; rfl
    · change (1 : ℤ) < 0 at hlt_val; omega
    · exact absurd hlt_val (lt_irrefl _)

/-- Separation witness: `TwistChang` is NOT strongly `(\mathbb{Z}, 1)`-perfect (because it is
non-symmetric), showing that `IsStronglyPerfect` is strictly stronger than `IsPerfect`. -/
theorem TwistChang.not_isStronglyPerfect_int_one : ¬ IsStronglyPerfect ℤ 1 TwistChang :=
  fun h ↦ TwistChang.not_isSymmetricPseudoMV h.isSymmetricPseudoMV

/-- Positive witness: the first-coordinate fibers of `UnitIntervalPseudoMV.lexFstHom` form a
$(\mathbb{Z}, 1)$-perfect decomposition of the nontrivial algebra
`UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩`. -/
theorem isPerfectDecomposition_lexFstHom_int_one :
    IsPerfectDecomposition
      (fun s : UnitIntervalPseudoMV ℤ 1 ↦
        {x : UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩ |
          UnitIntervalPseudoMV.lexFstHom x = s}) :=
  isPerfectDecomposition_preimage_of_surjective UnitIntervalPseudoMV.lexFstHom_surjective
    (fun _ _ hlt ↦ LexLatticeProd.le_iff.mpr <| Or.inl <|
      lt_of_le_not_ge (UnitIntervalPseudoMV.le_def.mp hlt.le)
        (fun hge ↦ hlt.not_ge (UnitIntervalPseudoMV.le_def.mpr hge)))

/-- Positive witness: `UnitIntervalPseudoMV.lexInlHom ℤ` is a strong central section for the
first-coordinate decomposition of `UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩`. -/
theorem isStrongPerfectSection_lexInlHom_int_one :
    IsStrongPerfectSection
      (fun s : UnitIntervalPseudoMV ℤ 1 ↦
        {x : UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩ |
          UnitIntervalPseudoMV.lexFstHom x = s})
      (UnitIntervalPseudoMV.lexInlHom (H := ℤ) (u := (1 : ℤ)) ℤ) := by
  refine ⟨fun t ↦ ⟨UnitIntervalPseudoMV.lexFstHom_lexInlHom t, ?_⟩, fun s t hst ↦ ?_,
    map_one (UnitIntervalPseudoMV.lexInlHom ℤ)⟩
  · rw [mem_center_universalGroup_iff]
    intro x
    have hcomm :
        (UnitIntervalPseudoMV.lexInlHom ℤ t).val + x.val =
          x.val + (UnitIntervalPseudoMV.lexInlHom ℤ t).val :=
      (AddSubgroup.mem_center_iff.mp (LexLatticeProd.inl_mem_center t.val) x.val).symm
    refine ⟨UnitIntervalPseudoMV.ext (by rw [UnitIntervalPseudoMV.val_add,
      UnitIntervalPseudoMV.val_add, hcomm]), UnitIntervalPseudoMV.ext ?_⟩
    rw [UnitIntervalPseudoMV.val_pCarry, UnitIntervalPseudoMV.val_pCarry,
      add_assoc (-(⟨1, 0⟩ : LexLatticeProd ℤ ℤ)),
      add_assoc (-(⟨1, 0⟩ : LexLatticeProd ℤ ℤ)), hcomm]
  · exact ⟨hst.map (UnitIntervalPseudoMV.lexInlHom ℤ),
      (map_add (UnitIntervalPseudoMV.lexInlHom ℤ) s t).symm⟩

/-- Negative witness: `ThreeChain` is NOT `(\mathbb{Z}, 1)`-perfect because `ThreeChain.half` is a
fixed point of `pNegL` whereas `1 - s ≠ s` for every `s : ℤ`. -/
theorem ThreeChain.not_isPerfect_int_one : ¬ IsPerfect ℤ 1 ThreeChain := by
  intro h; obtain ⟨π, _, _⟩ := isPerfect_iff_exists_surjective_hom.mp h
  have hfix := congrArg UnitIntervalPseudoMV.val (map_pNegL π ThreeChain.half)
  rw [ThreeChain.pNegL_half, UnitIntervalPseudoMV.val_pNegL] at hfix; omega

/-- Negative witness: no family `P : UnitIntervalPseudoMV ℤ 1 → Set ThreeChain` is a
$(\mathbb{Z}, 1)$-perfect decomposition of the nontrivial algebra `ThreeChain`. -/
theorem ThreeChain.not_isPerfectDecomposition_int_one
    (P : UnitIntervalPseudoMV ℤ 1 → Set ThreeChain) :
    ¬ IsPerfectDecomposition P :=
  fun hP ↦ ThreeChain.not_isPerfect_int_one ⟨P, hP⟩

/-- Concrete negative witness: the constant universal family on `ThreeChain` is not a
$(\mathbb{Z}, 1)$-perfect decomposition. -/
theorem ThreeChain.not_isPerfectDecomposition_const_univ_int_one :
    ¬ IsPerfectDecomposition
      (fun _ : UnitIntervalPseudoMV ℤ 1 ↦ (Set.univ : Set ThreeChain)) :=
  ThreeChain.not_isPerfectDecomposition_int_one _

/-- Negative witness: no $(\mathbb{Z}, 1)$-perfect decomposition of the nontrivial algebra
`TwistChang` admits a strong central section. -/
theorem TwistChang.not_isStrongPerfectSection_int_one
    {P : UnitIntervalPseudoMV ℤ 1 → Set TwistChang}
    {c : UnitIntervalPseudoMV ℤ 1 → TwistChang}
    (hP : IsPerfectDecomposition P) :
    ¬ IsStrongPerfectSection P c :=
  fun hc ↦ TwistChang.not_isStronglyPerfect_int_one ⟨P, c, hP, hc⟩

/-- Negative witness: `ThreeChain` is NOT strongly `(\mathbb{Z}, 1)`-perfect. -/
theorem ThreeChain.not_isStronglyPerfect_int_one : ¬ IsStronglyPerfect ℤ 1 ThreeChain :=
  fun h ↦ ThreeChain.not_isPerfect_int_one h.isPerfect
end PseudoMVAlgebra
end NontrivialWitnesses

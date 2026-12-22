module

public import PaperLib.GroupTheory.Commutator.ThreeSubgroups
public import PaperLib.GroupTheory.Profinite.AdicFiltration
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Lazard's Associated Graded Lie Ring of a Strongly Central Filtration

For a group $G$ and a $0$-indexed strongly central filtration $F_0 = G \ge F_1 \ge \cdots$
(`PaperLib.Subgroup.IsStronglyCentralFiltration F`, with $[F_m, F_n] \le F_{m + n + 1}$), Michel
Lazard (1954) showed that $[x, y] = x y x^{-1} y^{-1}$ descends to a $\mathbb{Z}$-bilinear bracket
on $\mathrm{gr}^F(G) = \bigoplus_{m \ge 0} (F_m / F_{m + 1})_{\mathrm{add}}$ whose Jacobi identity
reflects the Hall–Witt identity. Building on `PaperLib.Subgroup.IsStronglyCentralFiltration`, we
construct graded pieces and symbols, prove bimultiplicativity, coset descent, skew-symmetry, and
the homogeneous Leibniz identity, assemble the `LieRing` structure and functoriality, and
specialize to `Group.LowerCentralLieRing G` with abelianization, nilpotent/perfect
characterizations, and $D_4$.

## Main declarations

* `PaperLib.Subgroup.IsStronglyCentralFiltration.GradedPiece`, `gradedSymbol`, `gradedPieceCongr`,
  `AssociatedGraded`, `gradedOf`, `gradedLof`.
* `PaperLib.Subgroup.IsStronglyCentralFiltration.gradedBracketBilin`, `gradedBracketBilin_unique`,
  `gradedBracketBilin_swap`, `gradedBracketBilin_self`, `gradedBracketBilin_leibniz`.
* `PaperLib.Subgroup.IsStronglyCentralFiltration.instLieRingAssociatedGraded`, `gradedPieceMap`,
  `associatedGradedLieHom`, `associatedGradedLieHom_id`, `associatedGradedLieHom_comp`.
* `Group.LowerCentralLieRing`, `Group.lowerCentralLieOf`, `Group.lowerCentralGradedPieceZeroEquiv`,
  `Group.isMulCommutative_iff_subsingleton_lowerCentralGradedPiece_one`,
  `Group.isPerfect_iff_subsingleton_lowerCentralLieRing`,
  `DihedralGroup.lowerCentralLieRing_bracket_sr_r_four_ne_zero`.
-/

public section

open Subgroup DirectSum
open PaperLib.Subgroup
  (IsStronglyCentralFiltration isStronglyCentralFiltration_lowerCentralSeries)
open scoped commutatorElement

/-! ### 1. Graded Pieces, Additive Quotient Symbols, and Associated Graded Group -/
namespace PaperLib.Subgroup.IsStronglyCentralFiltration
open _root_.Subgroup
section GradedPieces

variable {G : Type*} [Group G] {F : ℕ → Subgroup G}

/-- Along a strongly central filtration $F$, $(F_{m + 1}).\mathrm{subgroupOf}(F_m)$ is normal. -/
theorem normal_subgroupOf_succ (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    ((F (m + 1)).subgroupOf (F m)).Normal := by
  have _ : (F (m + 1)).Normal := hF.normal (m + 1); infer_instance

/-- Along a strongly central filtration $F$, $[F_m, F_m] \le F_{2 m + 1} \le F_{m + 1}$. -/
theorem commutator_self_le_succ (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    ⁅F m, F m⁆ ≤ F (m + 1) := (hF.2.2 m m).trans (hF.2.1 (by omega))

/-- Explicit `CommGroup` structure on the factor quotient $F_m / (F_{m + 1} \cap F_m)$. -/
@[instance_reducible]
def commGroupQuotientSubgroupOfSucc (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    CommGroup (↥(F m) ⧸ (F (m + 1)).subgroupOf (F m)) :=
  { @QuotientGroup.Quotient.group _ _ _ (hF.normal_subgroupOf_succ m) with
    mul_comm := fun a b ↦ by
      let _ : ((F (m + 1)).subgroupOf (F m)).Normal := hF.normal_subgroupOf_succ m
      change a * b = b * a
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq_iff_div_mem,
        div_eq_mul_inv, mul_inv_rev, ← mul_assoc, ← commutatorElement_def, mem_subgroupOf]
      exact hF.commutator_self_le_succ m (commutator_mem_commutator y.property x.property) }

/-- Commutativity of the multiplicative quotient group $F_m / F_{m + 1}$. -/
theorem isMulCommutative_quotient_subgroupOf_succ (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    @IsMulCommutative (↥(F m) ⧸ (F (m + 1)).subgroupOf (F m))
      (hF.commGroupQuotientSubgroupOfSucc m).toMul :=
  let _ := hF.commGroupQuotientSubgroupOfSucc m; inferInstance

/-- The $m$-th graded piece $\mathrm{gr}_m^F(G) = (F_m / F_{m + 1})_{\mathrm{add}}$. -/
@[expose] def GradedPiece (_hF : IsStronglyCentralFiltration F) (m : ℕ) : Type _ :=
  Additive (↥(F m) ⧸ (F (m + 1)).subgroupOf (F m))

/-- Definitional unfolding of `PaperLib.Subgroup.IsStronglyCentralFiltration.GradedPiece`. -/
theorem gradedPiece_def (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    hF.GradedPiece m = Additive (↥(F m) ⧸ (F (m + 1)).subgroupOf (F m)) := rfl

/-- Additive abelian group structure on $\mathrm{gr}_m^F(G)$. -/
instance instAddCommGroupGradedPiece (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    AddCommGroup (hF.GradedPiece m) :=
  @Additive.addCommGroup _ (hF.commGroupQuotientSubgroupOfSucc m)

/-- Additive quotient symbol $\sigma_m^F : F_m \to \mathrm{gr}_m^F(G)$. -/
def gradedSymbol (hF : IsStronglyCentralFiltration F) (m : ℕ) (x : ↥(F m)) :
    hF.GradedPiece m := Additive.ofMul (QuotientGroup.mk x)

/-- Definitional unfolding of `PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol`. -/
theorem gradedSymbol_def (hF : IsStronglyCentralFiltration F) (m : ℕ) (x : ↥(F m)) :
    hF.gradedSymbol m x = Additive.ofMul (QuotientGroup.mk x) := by rw [gradedSymbol]

@[simp, grind =] theorem gradedSymbol_one (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    hF.gradedSymbol m 1 = 0 := by let _ := hF.normal_subgroupOf_succ m; rw [gradedSymbol_def]; rfl

@[simp, grind =] theorem gradedSymbol_mul (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (x y : ↥(F m)) : hF.gradedSymbol m (x * y) = hF.gradedSymbol m x + hF.gradedSymbol m y := by
  let _ := hF.normal_subgroupOf_succ m
  rw [gradedSymbol_def, gradedSymbol_def, gradedSymbol_def]; rfl

@[simp, grind =] theorem gradedSymbol_inv (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (x : ↥(F m)) : hF.gradedSymbol m x⁻¹ = -hF.gradedSymbol m x := by
  let _ := hF.normal_subgroupOf_succ m; rw [gradedSymbol_def, gradedSymbol_def]; rfl

@[simp, grind =] theorem gradedSymbol_pow (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (x : ↥(F m)) (k : ℕ) : hF.gradedSymbol m (x ^ k) = k • hF.gradedSymbol m x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, gradedSymbol_mul, ih, succ_nsmul]

@[simp, grind =] theorem gradedSymbol_zpow (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (x : ↥(F m)) (k : ℤ) : hF.gradedSymbol m (x ^ k) = k • hF.gradedSymbol m x := by
  cases k with
  | ofNat k => simp
  | negSucc k => simp [negSucc_zsmul]

@[simp, grind =] theorem gradedSymbol_eq_zero_iff (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (x : ↥(F m)) : hF.gradedSymbol m x = 0 ↔ (x : G) ∈ F (m + 1) := by
  let _ := hF.normal_subgroupOf_succ m; rw [gradedSymbol_def]
  change QuotientGroup.mk (s := (F (m + 1)).subgroupOf (F m)) x = 1 ↔ (x : G) ∈ F (m + 1)
  rw [QuotientGroup.eq_one_iff, mem_subgroupOf]

/-- Two elements $x, y \in F_m$ have the same graded symbol iff $x^{-1} y \in F_{m + 1}$. -/
theorem gradedSymbol_eq_gradedSymbol_iff (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (x y : ↥(F m)) :
    hF.gradedSymbol m x = hF.gradedSymbol m y ↔ (x : G)⁻¹ * (y : G) ∈ F (m + 1) := by
  rw [eq_comm, ← sub_eq_zero, sub_eq_add_neg, add_comm, ← gradedSymbol_inv, ← gradedSymbol_mul,
    gradedSymbol_eq_zero_iff, coe_mul, coe_inv]

/-- Surjectivity of $\sigma_m^F : F_m \twoheadrightarrow \mathrm{gr}_m^F(G)$. -/
theorem gradedSymbol_surjective (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    Function.Surjective (hF.gradedSymbol m) := fun u ↦ by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective
    (Additive.toMul (u : Additive (↥(F m) ⧸ (F (m + 1)).subgroupOf (F m))))
  exact ⟨x, (gradedSymbol_def hF m x).trans hx⟩

/-- Bundled multiplicative homomorphism $F_m \to \mathrm{Multiplicative}(\mathrm{gr}_m^F(G))$. -/
def gradedSymbolHom (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    ↥(F m) →* Multiplicative (hF.GradedPiece m) where
  toFun x := Multiplicative.ofAdd (hF.gradedSymbol m x)
  map_one' := by simp
  map_mul' x y := by simp [ofAdd_add]

/-- Definitional unfolding of `PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbolHom`. -/
theorem gradedSymbolHom_def (hF : IsStronglyCentralFiltration F) (m : ℕ) (x : ↥(F m)) :
    hF.gradedSymbolHom m x = Multiplicative.ofAdd (hF.gradedSymbol m x) := by
  rw [gradedSymbolHom]; rfl

@[simp, grind =] theorem toAdd_gradedSymbolHom (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (x : ↥(F m)) : Multiplicative.toAdd (hF.gradedSymbolHom m x) = hF.gradedSymbol m x := by
  rw [gradedSymbolHom_def, toAdd_ofAdd]

/-- The $m$-th graded piece $\mathrm{gr}_m^F(G)$ is trivial iff $F_m = F_{m + 1}$. -/
theorem subsingleton_gradedPiece_iff (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    Subsingleton (hF.GradedPiece m) ↔ F m = F (m + 1) := by
  refine ⟨fun _ ↦ le_antisymm (fun g hg ↦
    (hF.gradedSymbol_eq_zero_iff m ⟨g, hg⟩).mp (Subsingleton.elim _ _)) (hF.2.1 (Nat.le_succ m)),
    fun heq ↦ ⟨fun u v ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u
  obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective m v
  exact ((hF.gradedSymbol_eq_zero_iff m x).mpr (heq ▸ x.property)).trans
    ((hF.gradedSymbol_eq_zero_iff m y).mpr (heq ▸ y.property)).symm

private def gradedPieceCongrAdd (hF : IsStronglyCentralFiltration F) {a b : ℕ} (hab : a = b) :
    hF.GradedPiece a ≃+ hF.GradedPiece b := hab ▸ AddEquiv.refl (hF.GradedPiece a)

/-- $\mathbb{Z}$-linear equivalence $\mathrm{gr}_a^F(G) \simeq_{\mathbb{Z}} \mathrm{gr}_b^F(G)$
along $a = b$. -/
def gradedPieceCongr (hF : IsStronglyCentralFiltration F) {a b : ℕ} (hab : a = b) :
    hF.GradedPiece a ≃ₗ[ℤ] hF.GradedPiece b := (hF.gradedPieceCongrAdd hab).toIntLinearEquiv

/-- Definitional unfolding of `PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceCongr`. -/
theorem gradedPieceCongr_def (hF : IsStronglyCentralFiltration F) {a b : ℕ} (hab : a = b)
    (u : hF.GradedPiece a) :
    hF.gradedPieceCongr hab u = cast (congrArg hF.GradedPiece hab) u := by
  subst hab; rw [gradedPieceCongr, gradedPieceCongrAdd]; rfl

@[simp, grind =] theorem gradedPieceCongr_rfl (hF : IsStronglyCentralFiltration F) (a : ℕ)
    (u : hF.GradedPiece a) : hF.gradedPieceCongr rfl u = u := by rw [gradedPieceCongr_def, cast_eq]

@[simp, grind =] theorem gradedPieceCongr_symm (hF : IsStronglyCentralFiltration F) {a b : ℕ}
    (hab : a = b) : (hF.gradedPieceCongr hab).symm = hF.gradedPieceCongr hab.symm := by
  subst hab; ext u; rw [LinearEquiv.symm_apply_eq, gradedPieceCongr_rfl, gradedPieceCongr_rfl]

@[simp, grind =] theorem gradedPieceCongr_trans (hF : IsStronglyCentralFiltration F) {a b c : ℕ}
    (hab : a = b) (hbc : b = c) (u : hF.GradedPiece a) :
    hF.gradedPieceCongr hbc (hF.gradedPieceCongr hab u) =
      hF.gradedPieceCongr (hab.trans hbc) u := by subst hab; subst hbc; simp

@[simp, grind =] theorem gradedPieceCongr_gradedSymbol (hF : IsStronglyCentralFiltration F)
    {a b : ℕ} (hab : a = b) (x : ↥(F a)) :
    hF.gradedPieceCongr hab (hF.gradedSymbol a x) =
      hF.gradedSymbol b ⟨(x : G), hab ▸ x.property⟩ := by
  subst hab; simp

/-- Associated graded additive group $\mathrm{gr}^F(G) = \bigoplus_{m = 0}^\infty
\mathrm{gr}_m^F(G)$. -/
@[expose] def AssociatedGraded (hF : IsStronglyCentralFiltration F) : Type _ :=
  ⨁ m : ℕ, hF.GradedPiece m

/-- Definitional unfolding of `PaperLib.Subgroup.IsStronglyCentralFiltration.AssociatedGraded`. -/
theorem associatedGraded_def (hF : IsStronglyCentralFiltration F) :
    hF.AssociatedGraded = (⨁ m : ℕ, hF.GradedPiece m) := rfl

/-- Additive abelian group structure on $\mathrm{gr}^F(G)$. -/
instance instAddCommGroupAssociatedGraded (hF : IsStronglyCentralFiltration F) :
    AddCommGroup hF.AssociatedGraded :=
  inferInstanceAs (AddCommGroup (⨁ m : ℕ, hF.GradedPiece m))

/-- Canonical $\mathbb{Z}$-module structure on $\mathrm{gr}^F(G)$. -/
instance instModuleIntAssociatedGraded (hF : IsStronglyCentralFiltration F) :
    Module ℤ hF.AssociatedGraded := inferInstanceAs (Module ℤ (⨁ m : ℕ, hF.GradedPiece m))

/-- Homogeneous additive inclusion $\iota_m^F : \mathrm{gr}_m^F(G) \hookrightarrow
\mathrm{gr}^F(G)$. -/
def gradedOf (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    hF.GradedPiece m →+ hF.AssociatedGraded := DirectSum.of hF.GradedPiece m

/-- Definitional unfolding of `PaperLib.Subgroup.IsStronglyCentralFiltration.gradedOf`. -/
theorem gradedOf_def (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    hF.gradedOf m = DirectSum.of hF.GradedPiece m := by rw [gradedOf]

/-- Homogeneous $\mathbb{Z}$-linear inclusion $\mathrm{gr}_m^F(G) \to_{\mathbb{Z}}
\mathrm{gr}^F(G)$. -/
def gradedLof (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    hF.GradedPiece m →ₗ[ℤ] hF.AssociatedGraded := DirectSum.lof ℤ ℕ hF.GradedPiece m

/-- Definitional unfolding of `PaperLib.Subgroup.IsStronglyCentralFiltration.gradedLof`. -/
theorem gradedLof_def (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    hF.gradedLof m = DirectSum.lof ℤ ℕ hF.GradedPiece m := by rw [gradedLof]

@[simp, grind =] theorem gradedLof_apply (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (u : hF.GradedPiece m) : hF.gradedLof m u = hF.gradedOf m u := by
  rw [gradedLof, gradedOf]; exact DirectSum.lof_eq_of ℤ ℕ hF.GradedPiece m u

/-- Homogeneous induction principle on `hF.AssociatedGraded`. -/
@[elab_as_elim]
protected theorem induction_on {hF : IsStronglyCentralFiltration F}
    {motive : hF.AssociatedGraded → Prop} (x : hF.AssociatedGraded) (zero : motive 0)
    (of : ∀ (m : ℕ) (u : hF.GradedPiece m), motive (hF.gradedOf m u))
    (add : ∀ x y : hF.AssociatedGraded, motive x → motive y → motive (x + y)) : motive x :=
  DirectSum.induction_on (β := hF.GradedPiece) x zero (fun m u ↦ of m u) add

/-- Injectivity of $\iota_m^F : \mathrm{gr}_m^F(G) \hookrightarrow \mathrm{gr}^F(G)$. -/
theorem gradedOf_injective (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    Function.Injective (hF.gradedOf m) := by rw [gradedOf]; exact DirectSum.of_injective m

@[simp, grind =] theorem gradedOf_gradedPieceCongr (hF : IsStronglyCentralFiltration F) {a b : ℕ}
    (hab : a = b) (u : hF.GradedPiece a) :
    hF.gradedOf b (hF.gradedPieceCongr hab u) = hF.gradedOf a u := by subst hab; simp

/-- The associated graded group $\mathrm{gr}^F(G)$ is trivial iff every graded piece
$\mathrm{gr}_m^F(G)$ is trivial. -/
theorem subsingleton_associatedGraded_iff (hF : IsStronglyCentralFiltration F) :
    Subsingleton hF.AssociatedGraded ↔ ∀ m, Subsingleton (hF.GradedPiece m) :=
  ⟨fun hsub m ↦
      ⟨fun u v ↦ hF.gradedOf_injective m (hsub.elim (hF.gradedOf m u) (hF.gradedOf m v))⟩,
    fun hall ↦ ⟨fun _ _ ↦ DirectSum.ext fun m ↦ (hall m).elim _ _⟩⟩

/-! ### 2. Bimultiplicativity, Coset Descent, and Skew-Symmetry -/

/-- Each filtration subgroup $F_k$ is invariant under conjugation in $G$. -/
theorem conj_mem (hF : IsStronglyCentralFiltration F) {k : ℕ} {z : G} (hz : z ∈ F k) (g : G) :
    g * z * g⁻¹ ∈ F k := (hF.normal k).conj_mem z hz g

/-- For $z \in F_k$ and $g \in G$, $[g, z] \in F_{k + 1}$. -/
theorem commutatorElement_left_mem_succ (hF : IsStronglyCentralFiltration F) {k : ℕ} {z : G}
    (hz : z ∈ F k) (g : G) : ⁅g, z⁆ ∈ F (k + 1) :=
  by simpa only [zero_add] using hF.2.2 0 k (commutator_mem_commutator (hF.1.symm ▸ mem_top g) hz)

/-- Conjugation preserves cosets modulo $F_{k + 1}$: $(g z g^{-1}) z^{-1} \in F_{k + 1}$. -/
theorem conj_mul_inv_mem_succ (hF : IsStronglyCentralFiltration F) {k : ℕ} {z : G}
    (hz : z ∈ F k) (g : G) : g * z * g⁻¹ * z⁻¹ ∈ F (k + 1) := by
  rw [← commutatorElement_def]; exact hF.commutatorElement_left_mem_succ hz g

/-- Conjugation acts trivially on graded symbols: $\sigma_k^F(g z g^{-1}) = \sigma_k^F(z)$. -/
@[simp, grind =] theorem gradedSymbol_conj (hF : IsStronglyCentralFiltration F) (k : ℕ)
    (z : ↥(F k)) (g : G) (hgz : g * (z : G) * g⁻¹ ∈ F k := hF.conj_mem z.property g) :
    hF.gradedSymbol k ⟨g * (z : G) * g⁻¹, hgz⟩ = hF.gradedSymbol k z := by
  rw [eq_comm, gradedSymbol_eq_gradedSymbol_iff]
  have hconj := (hF.normal (k + 1)).conj_mem _ (hF.conj_mul_inv_mem_succ z.property g) (z : G)⁻¹
  have heq : (z : G)⁻¹ * (g * (z : G) * g⁻¹ * (z : G)⁻¹) * ((z : G)⁻¹)⁻¹ =
      (z : G)⁻¹ * (g * (z : G) * g⁻¹) := by simp [mul_assoc]
  rwa [heq] at hconj

/-- For $x \in F_m$ and $y \in F_n$, $[x, y] \in F_{m + n + 1}$. -/
theorem commutatorElement_mem_add_one (hF : IsStronglyCentralFiltration F) {m n : ℕ} {x y : G}
    (hx : x ∈ F m) (hy : y ∈ F n) : ⁅x, y⁆ ∈ F (m + n + 1) :=
  hF.2.2 m n (commutator_mem_commutator hx hy)

/-- Left multiplicativity of the graded commutator symbol: $\sigma_{m + n + 1}^F([x x', y]) =
\sigma_{m + n + 1}^F([x, y]) + \sigma_{m + n + 1}^F([x', y])$. -/
theorem gradedSymbol_commutatorElement_mul_left (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (x x' : ↥(F m)) (y : ↥(F n)) :
    hF.gradedSymbol (m + n + 1)
        ⟨⁅((x * x' : ↥(F m)) : G), (y : G)⁆,
          hF.commutatorElement_mem_add_one (x * x').property y.property⟩ =
      hF.gradedSymbol (m + n +
        1) ⟨⁅(x : G), (y : G)⁆, hF.commutatorElement_mem_add_one x.property y.property⟩ +
        hF.gradedSymbol (m + n + 1)
          ⟨⁅(x' : G), (y : G)⁆, hF.commutatorElement_mem_add_one x'.property y.property⟩ := by
  have h1 := hF.commutatorElement_mem_add_one x'.property y.property
  have h2 := hF.commutatorElement_mem_add_one x.property y.property
  have hconj := hF.conj_mem h1 (x : G)
  have hsplit : (⟨⁅((x * x' : ↥(F m)) : G), (y : G)⁆,
      hF.commutatorElement_mem_add_one (x * x').property y.property⟩ : ↥(F (m + n + 1))) =
      ⟨(x : G) * ⁅(x' : G), (y : G)⁆ * (x : G)⁻¹, hconj⟩ * ⟨⁅(x : G), (y : G)⁆, h2⟩ := by
    ext; simp only [coe_mul, commutatorElement_mul_left_eq_conj_mul]
  rw [hsplit, gradedSymbol_mul,
    hF.gradedSymbol_conj (m + n + 1) ⟨⁅(x' : G), (y : G)⁆, h1⟩ (x : G) hconj]
  exact add_comm _ _

/-- Right multiplicativity of the graded commutator symbol: $\sigma_{m + n + 1}^F([x, y y']) =
\sigma_{m + n + 1}^F([x, y]) + \sigma_{m + n + 1}^F([x, y'])$. -/
theorem gradedSymbol_commutatorElement_mul_right (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (x : ↥(F m)) (y y' : ↥(F n)) :
    hF.gradedSymbol (m + n + 1)
        ⟨⁅(x : G), ((y * y' : ↥(F n)) : G)⁆,
          hF.commutatorElement_mem_add_one x.property (y * y').property⟩ =
      hF.gradedSymbol (m + n +
        1) ⟨⁅(x : G), (y : G)⁆, hF.commutatorElement_mem_add_one x.property y.property⟩ +
        hF.gradedSymbol (m + n + 1)
          ⟨⁅(x : G), (y' : G)⁆, hF.commutatorElement_mem_add_one x.property y'.property⟩ := by
  have h1 := hF.commutatorElement_mem_add_one x.property y.property
  have h2 := hF.commutatorElement_mem_add_one x.property y'.property
  have hconj := hF.conj_mem h2 (y : G)
  have hsplit : (⟨⁅(x : G), ((y * y' : ↥(F n)) : G)⁆,
      hF.commutatorElement_mem_add_one x.property (y * y').property⟩ : ↥(F (m + n + 1))) =
      ⟨⁅(x : G), (y : G)⁆, h1⟩ * ⟨(y : G) * ⁅(x : G), (y' : G)⁆ * (y : G)⁻¹, hconj⟩ := by
    ext; simp only [coe_mul, commutatorElement_mul_right_eq_mul_conj, mul_assoc]
  rw [hsplit, gradedSymbol_mul,
    hF.gradedSymbol_conj (m + n + 1) ⟨⁅(x : G), (y' : G)⁆, h2⟩ (y : G) hconj]

/-- Coset invariance of the graded commutator symbol: if $x_1^{-1} x_2 \in F_{m + 1}$ and
$y_1^{-1} y_2 \in F_{n + 1}$, then $\sigma_{m + n + 1}^F([x_1, y_1]) = \sigma_{m + n + 1}^F([x_2,
y_2])$. -/
theorem gradedSymbol_commutatorElement_congr (hF : IsStronglyCentralFiltration F) {m n : ℕ}
    {x₁ x₂ : ↥(F m)} {y₁ y₂ : ↥(F n)}
    (hx : (x₁ : G)⁻¹ * (x₂ : G) ∈ F (m + 1)) (hy : (y₁ : G)⁻¹ * (y₂ : G) ∈ F (n + 1)) :
    hF.gradedSymbol (m + n + 1)
        ⟨⁅(x₁ : G), (y₁ : G)⁆, hF.commutatorElement_mem_add_one x₁.property y₁.property⟩ =
      hF.gradedSymbol (m + n + 1)
        ⟨⁅(x₂ : G), (y₂ : G)⁆, hF.commutatorElement_mem_add_one x₂.property y₂.property⟩ := by
  let h : ↥(F m) := ⟨(x₁ : G)⁻¹ * (x₂ : G), hF.2.1 (Nat.le_succ m) hx⟩
  let k : ↥(F n) := ⟨(y₁ : G)⁻¹ * (y₂ : G), hF.2.1 (Nat.le_succ n) hy⟩
  have hx₂ : x₂ = x₁ * h := by ext; simp [h]
  have hy₂ : y₂ = y₁ * k := by ext; simp [k]
  have hh0 : hF.gradedSymbol (m + n + 1)
      ⟨⁅(h : G), (y₁ : G)⁆, hF.commutatorElement_mem_add_one h.property y₁.property⟩ = 0 :=
    (hF.gradedSymbol_eq_zero_iff _ _).mpr <|
      (hF.2.1 (by omega : m + n + 2 ≤
        (m + 1) + n + 1)) (hF.commutatorElement_mem_add_one hx y₁.property)
  have hk0 : hF.gradedSymbol (m + n + 1)
      ⟨⁅(x₂ : G), (k : G)⁆, hF.commutatorElement_mem_add_one x₂.property k.property⟩ = 0 :=
    (hF.gradedSymbol_eq_zero_iff _ _).mpr <|
      (hF.2.1 (by omega : m + n + 2 ≤
        m + (n + 1) + 1)) (hF.commutatorElement_mem_add_one x₂.property hy)
  have hl := hF.gradedSymbol_commutatorElement_mul_left m n x₁ h y₁
  have hr := hF.gradedSymbol_commutatorElement_mul_right m n x₂ y₁ k
  rw [hh0, add_zero] at hl; rw [hk0, add_zero] at hr
  refine hl.symm.trans (Eq.trans ?_ (hr.symm.trans ?_))
  · congr 1; ext; rw [hx₂]
  · congr 1; ext; rw [hy₂]

private def bracketRightAux (hF : IsStronglyCentralFiltration F) (m n : ℕ) (x : ↥(F m)) :
    ↥(F n) →* Multiplicative (hF.GradedPiece (m + n + 1)) where
  toFun y := Multiplicative.ofAdd
    (hF.gradedSymbol (m + n +
      1) ⟨⁅(x : G), (y : G)⁆, hF.commutatorElement_mem_add_one x.property y.property⟩)
  map_one' := by rw [← ofAdd_zero]; congr 1; rw [gradedSymbol_eq_zero_iff]; simp
  map_mul' y y' := by
    rw [← ofAdd_add]; congr 1; exact hF.gradedSymbol_commutatorElement_mul_right m n x y y'

private def bracketRight (hF : IsStronglyCentralFiltration F) (m n : ℕ) (x : ↥(F m)) :
    hF.GradedPiece n →+ hF.GradedPiece (m + n + 1) :=
  let _ := hF.normal_subgroupOf_succ n
  MonoidHom.toAdditiveLeft <| QuotientGroup.lift ((F (n + 1)).subgroupOf (F n))
    (bracketRightAux hF m n x) fun y hy ↦ by
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (hF.gradedSymbol (m + n + 1)
        ⟨⁅(x : G), (y : G)⁆, hF.commutatorElement_mem_add_one x.property y.property⟩) = 1
      rw [← ofAdd_zero]; congr 1; rw [gradedSymbol_eq_zero_iff]
      exact (hF.2.1 (by omega : m + n + 2 ≤ m + (n + 1) + 1))
        (hF.commutatorElement_mem_add_one x.property (mem_subgroupOf.mp hy))

private lemma bracketRight_gradedSymbol (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (x : ↥(F m)) (y : ↥(F n)) :
    bracketRight hF m n x (hF.gradedSymbol n y) =
      hF.gradedSymbol (m + n +
        1) ⟨⁅(x : G), (y : G)⁆, hF.commutatorElement_mem_add_one x.property y.property⟩ :=
  by rw [gradedSymbol_def]; rfl

private def bracketLeftAux (hF : IsStronglyCentralFiltration F) (m n : ℕ) :
    ↥(F m) →* Multiplicative (hF.GradedPiece n →+ hF.GradedPiece (m + n + 1)) where
  toFun x := Multiplicative.ofAdd (bracketRight hF m n x)
  map_one' := by
    rw [← ofAdd_zero]; congr 1; ext u; obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective n u
    rw [bracketRight_gradedSymbol, AddMonoidHom.zero_apply, gradedSymbol_eq_zero_iff]; simp
  map_mul' x x' := by
    rw [← ofAdd_add]; congr 1; ext u; obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective n u
    rw [AddMonoidHom.add_apply, bracketRight_gradedSymbol, bracketRight_gradedSymbol,
      bracketRight_gradedSymbol]
    exact hF.gradedSymbol_commutatorElement_mul_left m n x x' y

/-- Bi-additive graded commutator pairing $\mathrm{gr}_m^F(G) \to_+ \mathrm{gr}_n^F(G) \to_+
\mathrm{gr}_{m + n + 1}^F(G)$. -/
def gradedBracketAdd (hF : IsStronglyCentralFiltration F) (m n : ℕ) :
    hF.GradedPiece m →+ hF.GradedPiece n →+ hF.GradedPiece (m + n + 1) :=
  let _ := hF.normal_subgroupOf_succ m
  MonoidHom.toAdditiveLeft <| QuotientGroup.lift ((F (m + 1)).subgroupOf (F m))
    (bracketLeftAux hF m n) fun x hx ↦ by
      rw [MonoidHom.mem_ker]; change Multiplicative.ofAdd (bracketRight hF m n x) = 1
      rw [← ofAdd_zero]; congr 1; ext u; obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective n u
      rw [bracketRight_gradedSymbol, AddMonoidHom.zero_apply, gradedSymbol_eq_zero_iff]
      exact (hF.2.1 (by omega : m + n + 2 ≤ (m + 1) + n + 1))
        (hF.commutatorElement_mem_add_one (mem_subgroupOf.mp hx) y.property)

/-- $\mathbb{Z}$-bilinear graded commutator pairing $\beta_{m, n}^F : \mathrm{gr}_m^F(G)
\to_{\mathbb{Z}} \mathrm{gr}_n^F(G) \to_{\mathbb{Z}} \mathrm{gr}_{m + n + 1}^F(G)$. -/
def gradedBracketBilin (hF : IsStronglyCentralFiltration F) (m n : ℕ) :
    hF.GradedPiece m →ₗ[ℤ] hF.GradedPiece n →ₗ[ℤ] hF.GradedPiece (m + n + 1) :=
  LinearMap.mk₂ ℤ (fun u v ↦ hF.gradedBracketAdd m n u v)
    (fun u₁ u₂ v ↦ by rw [map_add, AddMonoidHom.add_apply])
    (fun c u v ↦ by rw [map_zsmul, AddMonoidHom.zsmul_apply])
    (fun u v₁ v₂ ↦ map_add _ v₁ v₂) (fun c u v ↦ map_zsmul _ c v)

/-- Definitional unfolding of `PaperLib.Subgroup.IsStronglyCentralFiltration.gradedBracketBilin`. -/
theorem gradedBracketBilin_def (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (u : hF.GradedPiece m) (v : hF.GradedPiece n) :
    hF.gradedBracketBilin m n u v = hF.gradedBracketAdd m n u v := by rw [gradedBracketBilin]; rfl

@[simp, grind =] theorem gradedBracketBilin_gradedSymbol (hF : IsStronglyCentralFiltration F)
    (m n : ℕ) (x : ↥(F m)) (y : ↥(F n)) :
    hF.gradedBracketBilin m n (hF.gradedSymbol m x) (hF.gradedSymbol n y) =
      hF.gradedSymbol (m + n +
        1) ⟨⁅(x : G), (y : G)⁆, hF.commutatorElement_mem_add_one x.property y.property⟩ :=
  by rw [gradedBracketBilin_def, gradedBracketAdd, gradedSymbol_def hF m x]; exact
    bracketRight_gradedSymbol hF m n x y

@[simp, grind =] theorem gradedBracketAdd_apply (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (u : hF.GradedPiece m) (v : hF.GradedPiece n) :
    hF.gradedBracketAdd m n u v = hF.gradedBracketBilin m n u v :=
  (hF.gradedBracketBilin_def m n u v).symm

/-- Uniqueness of the $\mathbb{Z}$-bilinear pairing $\beta_{m, n}^F$ determined by symbols. -/
theorem gradedBracketBilin_unique (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (B : hF.GradedPiece m →ₗ[ℤ] hF.GradedPiece n →ₗ[ℤ] hF.GradedPiece (m + n + 1))
    (hB : ∀ (x : ↥(F m)) (y : ↥(F n)), B (hF.gradedSymbol m x) (hF.gradedSymbol n y) =
      hF.gradedSymbol (m + n +
        1) ⟨⁅(x : G), (y : G)⁆, hF.commutatorElement_mem_add_one x.property y.property⟩) :
    B = hF.gradedBracketBilin m n := by
  ext u v; obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u
  obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective n v; rw [hB, gradedBracketBilin_gradedSymbol]

/-- Graded skew-symmetry of $\beta^F$: $\beta_{n, m}^F(v, u) = -\beta_{m, n}^F(u, v)$ modulo
degree identification. -/
theorem gradedBracketBilin_swap (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (u : hF.GradedPiece m) (v : hF.GradedPiece n) :
    hF.gradedPieceCongr (by omega : n + m + 1 = m + n + 1) (hF.gradedBracketBilin n m v u) =
      -hF.gradedBracketBilin m n u v := by
  obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u
  obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective n v
  rw [gradedBracketBilin_gradedSymbol, gradedBracketBilin_gradedSymbol,
    gradedPieceCongr_gradedSymbol, ← gradedSymbol_inv]
  congr 1; ext; exact (commutatorElement_inv (x : G) (y : G)).symm

/-- Same-degree skew-symmetry: $\beta_{m, m}^F(v, u) = -\beta_{m, m}^F(u, v)$. -/
theorem gradedBracketBilin_swap_same (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (u v : hF.GradedPiece m) : hF.gradedBracketBilin m m v u = -hF.gradedBracketBilin m m u v := by
  simpa only [gradedPieceCongr_rfl] using hF.gradedBracketBilin_swap m m u v

/-- Alternating diagonal law: $\beta_{m, m}^F(u, u) = 0$ for every $u \in \mathrm{gr}_m^F(G)$. -/
@[simp, grind =] theorem gradedBracketBilin_self (hF : IsStronglyCentralFiltration F) (m : ℕ)
    (u : hF.GradedPiece m) : hF.gradedBracketBilin m m u u = 0 := by
  obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u
  rw [gradedBracketBilin_gradedSymbol, gradedSymbol_eq_zero_iff]; simp

/-! ### 3. Lazard's Graded Lie Ring Theorem and Functoriality -/
private lemma gradedBracketBilin_swap_eq (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (u : hF.GradedPiece m) (v : hF.GradedPiece n) :
    hF.gradedBracketBilin n m v u = -hF.gradedPieceCongr (by omega : m + n + 1 = n + m + 1)
      (hF.gradedBracketBilin m n u v) := by
  have h := congrArg (hF.gradedPieceCongr (by omega : m + n + 1 = n + m + 1))
    (hF.gradedBracketBilin_swap m n u v)
  simpa only [gradedPieceCongr_trans, gradedPieceCongr_rfl, map_neg] using h

private lemma gradedPieceCongr_gradedBracketBilin_left (hF : IsStronglyCentralFiltration F)
    {a b c : ℕ} (hab : a = b) (u : hF.GradedPiece a) (v : hF.GradedPiece c) :
    hF.gradedBracketBilin b c (hF.gradedPieceCongr hab u) v =
      hF.gradedPieceCongr (congrArg (· + c + 1) hab) (hF.gradedBracketBilin a c u v) := by
  subst hab; simp

private lemma hallWitt_term_eval (hF : IsStronglyCentralFiltration F) {a b c d : ℕ}
    (hd : (a + b + 1) + c + 1 = d) (x : ↥(F a)) (y : ↥(F b)) (z : ↥(F c)) :
    hF.gradedSymbol d ⟨(x : G) * ⁅⁅(x : G)⁻¹, (y : G)⁆, (z : G)⁆ * (x : G)⁻¹,
        hF.conj_mem (hd ▸ hF.commutatorElement_mem_add_one
          (hF.commutatorElement_mem_add_one (inv_mem x.property) y.property) z.property) (x : G)⟩ =
      -hF.gradedPieceCongr hd (hF.gradedBracketBilin (a + b + 1) c
        (hF.gradedBracketBilin a b (hF.gradedSymbol a x) (hF.gradedSymbol b y))
        (hF.gradedSymbol c z)) := by
  have hmem := hF.commutatorElement_mem_add_one
    (hF.commutatorElement_mem_add_one (inv_mem x.property) y.property) z.property
  rw [hF.gradedSymbol_conj d ⟨⁅⁅(x : G)⁻¹, (y : G)⁆, (z : G)⁆, hd ▸ hmem⟩ (x : G),
    ← hF.gradedPieceCongr_gradedSymbol hd ⟨⁅⁅(x : G)⁻¹, (y : G)⁆, (z : G)⁆, hmem⟩, ← map_neg]
  congr 1
  have hx_inv : hF.gradedSymbol a ⟨(x : G)⁻¹, inv_mem x.property⟩ = -hF.gradedSymbol a x :=
    gradedSymbol_inv hF a x
  change hF.gradedBracketBilin (a + b + 1) c
    (hF.gradedBracketBilin a b (hF.gradedSymbol a ⟨(x : G)⁻¹,
      inv_mem x.property⟩) (hF.gradedSymbol b y))
    (hF.gradedSymbol c z) = _
  rw [hx_inv, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]

/-- **Homogeneous Leibniz / Jacobi identity** for the graded commutator pairing $\beta^F$,
deduced from the Hall–Witt identity `conj_commutatorElement_left_commutatorElement_mul`. -/
theorem gradedBracketBilin_leibniz (hF : IsStronglyCentralFiltration F) (m n p : ℕ)
    (u : hF.GradedPiece m) (v : hF.GradedPiece n) (w : hF.GradedPiece p) :
    hF.gradedBracketBilin m (n + p + 1) u (hF.gradedBracketBilin n p v w) =
      hF.gradedPieceCongr (by omega : (m + n + 1) + p + 1 = m + (n + p + 1) + 1)
          (hF.gradedBracketBilin (m + n + 1) p (hF.gradedBracketBilin m n u v) w) +
        hF.gradedPieceCongr (by omega : n + (m + p + 1) + 1 = m + (n + p + 1) + 1)
          (hF.gradedBracketBilin n (m + p + 1) v (hF.gradedBracketBilin m p u w)) := by
  obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u
  obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective n v
  obtain ⟨z, rfl⟩ := hF.gradedSymbol_surjective p w
  let d := m + (n + p + 1) + 1
  have hd1 : (m + n + 1) + p + 1 = d := by omega
  have hd2 : (p + m + 1) + n + 1 = d := by omega
  have hd3 : (n + p + 1) + m + 1 = d := by omega
  let c1 : ↥(F d) := ⟨(x : G) * ⁅⁅(x : G)⁻¹, (y : G)⁆, (z : G)⁆ * (x : G)⁻¹,
    hF.conj_mem (hd1 ▸ hF.commutatorElement_mem_add_one
      (hF.commutatorElement_mem_add_one (inv_mem x.property) y.property) z.property) (x : G)⟩
  let c2 : ↥(F d) := ⟨(z : G) * ⁅⁅(z : G)⁻¹, (x : G)⁆, (y : G)⁆ * (z : G)⁻¹,
    hF.conj_mem (hd2 ▸ hF.commutatorElement_mem_add_one
      (hF.commutatorElement_mem_add_one (inv_mem z.property) x.property) y.property) (z : G)⟩
  let c3 : ↥(F d) := ⟨(y : G) * ⁅⁅(y : G)⁻¹, (z : G)⁆, (x : G)⁆ * (y : G)⁻¹,
    hF.conj_mem (hd3 ▸ hF.commutatorElement_mem_add_one
      (hF.commutatorElement_mem_add_one (inv_mem y.property) z.property) x.property) (y : G)⟩
  have hprod : c1 * c2 * c3 = 1 := by
    ext; simpa only [c1, c2, c3, coe_mul, OneMemClass.coe_one, mul_assoc] using
      conj_commutatorElement_left_commutatorElement_mul (x : G) (y : G) (z : G)
  have hsum : hF.gradedSymbol d c1 + hF.gradedSymbol d c2 + hF.gradedSymbol d c3 = 0 := by
    rw [← gradedSymbol_mul, ← gradedSymbol_mul, hprod, gradedSymbol_one]
  have hs1 := hallWitt_term_eval hF hd1 x y z
  have hs2 : hF.gradedSymbol d c2 =
      -hF.gradedPieceCongr (by omega : n + (m + p + 1) + 1 = d)
        (hF.gradedBracketBilin n (m + p + 1) (hF.gradedSymbol n y)
          (hF.gradedBracketBilin m p (hF.gradedSymbol m x) (hF.gradedSymbol p z))) := by
    rw [hallWitt_term_eval hF hd2 z x y, gradedBracketBilin_swap_eq hF m p, map_neg,
      LinearMap.neg_apply, map_neg, neg_neg, gradedPieceCongr_gradedBracketBilin_left,
      gradedPieceCongr_trans, gradedBracketBilin_swap_eq hF n (m + p + 1), map_neg,
      gradedPieceCongr_trans]
  have hs3 : hF.gradedSymbol d c3 =
      hF.gradedBracketBilin m (n + p + 1) (hF.gradedSymbol m x)
        (hF.gradedBracketBilin n p (hF.gradedSymbol n y) (hF.gradedSymbol p z)) := by
    rw [hallWitt_term_eval hF hd3 y z x, gradedBracketBilin_swap_eq hF m (n + p + 1), map_neg,
      neg_neg, gradedPieceCongr_trans, gradedPieceCongr_rfl]
  rw [hs1, hs2, hs3] at hsum; linear_combination (norm := abel) hsum

/-- Global bi-additive Lie bracket on $\mathrm{gr}^F(G)$ extending the homogeneous pairings. -/
def associatedGradedBracket (hF : IsStronglyCentralFiltration F) :
    hF.AssociatedGraded →+ hF.AssociatedGraded →+ hF.AssociatedGraded :=
  DirectSum.toAddMonoid fun m ↦ (DirectSum.toAddMonoid fun n ↦
    ((hF.gradedBracketAdd m n).compr₂ (hF.gradedOf (m + n + 1))).flip).flip

/-- Lie bracket notation `⁅·, ·⁆` on $\mathrm{gr}^F(G)$. -/
instance instBracketAssociatedGraded (hF : IsStronglyCentralFiltration F) :
    Bracket hF.AssociatedGraded hF.AssociatedGraded where
  bracket x y := hF.associatedGradedBracket x y

@[simp, grind =] theorem associatedGradedBracket_apply (hF : IsStronglyCentralFiltration F)
    (x y : hF.AssociatedGraded) : hF.associatedGradedBracket x y = ⁅x, y⁆ := rfl

/-- Homogeneous Lie bracket law on $\mathrm{gr}^F(G)$: $[\iota_m^F(u), \iota_n^F(v)] = \iota_{m +
n + 1}^F(\beta_{m, n}^F(u, v))$. -/
@[simp, grind =] theorem gradedOf_lie_gradedOf (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (u : hF.GradedPiece m) (v : hF.GradedPiece n) :
    ⁅hF.gradedOf m u, hF.gradedOf n v⁆ = hF.gradedOf (m + n + 1) (hF.gradedBracketBilin m n u v) :=
  by
  change DirectSum.toAddMonoid (fun i ↦ (DirectSum.toAddMonoid fun j ↦
    ((hF.gradedBracketAdd i j).compr₂ (hF.gradedOf (i + j + 1))).flip).flip)
    (DirectSum.of hF.GradedPiece m u) (DirectSum.of hF.GradedPiece n v) = _
  simp

/-- Homogeneous Lie bracket formula on quotient symbols: $[\iota_m^F(\sigma_m^F(x)),
\iota_n^F(\sigma_n^F(y))] = \iota_{m + n + 1}^F(\sigma_{m + n + 1}^F([x, y]))$. -/
@[grind =] theorem gradedOf_gradedSymbol_lie (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (x : ↥(F m)) (y : ↥(F n)) :
    ⁅hF.gradedOf m (hF.gradedSymbol m x), hF.gradedOf n (hF.gradedSymbol n y)⁆ =
      hF.gradedOf (m + n + 1) (hF.gradedSymbol (m + n + 1)
        ⟨⁅(x : G), (y : G)⁆, hF.commutatorElement_mem_add_one x.property y.property⟩) := by
  rw [gradedOf_lie_gradedOf, gradedBracketBilin_gradedSymbol]

/-- Grading containment of the Lie bracket on homogeneous components: $[\iota_m^F(u),
\iota_n^F(v)] \in \mathrm{range}(\iota_{m + n + 1}^F)$. -/
theorem lie_mem_range_gradedLof (hF : IsStronglyCentralFiltration F) (m n : ℕ)
    (u : hF.GradedPiece m) (v : hF.GradedPiece n) :
    ⁅hF.gradedLof m u, hF.gradedLof n v⁆ ∈ LinearMap.range (hF.gradedLof (m + n + 1)) :=
  ⟨hF.gradedBracketBilin m n u v, by simp⟩

private lemma associatedGradedBracket_swap (hF : IsStronglyCentralFiltration F)
    (x y : hF.AssociatedGraded) :
    hF.associatedGradedBracket y x = -hF.associatedGradedBracket x y := by
  induction x using IsStronglyCentralFiltration.induction_on with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply, neg_zero]
  | add x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']; abel
  | of m u =>
    induction y using IsStronglyCentralFiltration.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply, neg_zero]
    | add y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']; abel
    | of n v =>
      rw [associatedGradedBracket_apply, associatedGradedBracket_apply, gradedOf_lie_gradedOf,
        gradedOf_lie_gradedOf, gradedBracketBilin_swap_eq, map_neg, gradedOf_gradedPieceCongr]

/-- **Lazard's Graded Lie Ring Theorem**: for any strongly central filtration $F$ on a group $G$,
$\mathrm{gr}^F(G) = \bigoplus_{m \ge 0} \mathrm{gr}_m^F(G)$ is a Lie ring under the commutator
bracket. -/
instance instLieRingAssociatedGraded (hF : IsStronglyCentralFiltration F) :
    LieRing hF.AssociatedGraded where
  add_lie x y z := by rw [← associatedGradedBracket_apply, map_add, AddMonoidHom.add_apply]; rfl
  lie_add x y z := by rw [← associatedGradedBracket_apply, map_add]; rfl
  lie_self x := by
    rw [← associatedGradedBracket_apply]
    induction x using IsStronglyCentralFiltration.induction_on with
    | zero => simp only [map_zero]
    | of m u =>
      rw [associatedGradedBracket_apply, gradedOf_lie_gradedOf, gradedBracketBilin_self, map_zero]
    | add x y hx hy =>
      simp only [map_add, AddMonoidHom.add_apply, hx, hy, zero_add, add_zero]
      rw [associatedGradedBracket_swap hF x y, neg_add_cancel]
  leibniz_lie x y z := by
    simp only [← associatedGradedBracket_apply]
    induction x using IsStronglyCentralFiltration.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply, add_zero]
    | add x x' hx hx' =>
      simp only [map_add, AddMonoidHom.add_apply]; linear_combination (norm := abel) hx + hx'
    | of m u =>
      induction y using IsStronglyCentralFiltration.induction_on with
      | zero => simp only [map_zero, AddMonoidHom.zero_apply, zero_add]
      | add y y' hy hy' =>
        simp only [map_add, AddMonoidHom.add_apply]; linear_combination (norm := abel) hy + hy'
      | of n v =>
        induction z using IsStronglyCentralFiltration.induction_on with
        | zero => simp only [map_zero, add_zero]
        | add z z' hz hz' => simp only [map_add]; linear_combination (norm := abel) hz + hz'
        | of p w =>
          simp only [associatedGradedBracket_apply, gradedOf_lie_gradedOf]
          rw [hF.gradedBracketBilin_leibniz m n p u v w, map_add,
            gradedOf_gradedPieceCongr, gradedOf_gradedPieceCongr]

/-- Canonical $\mathbb{Z}$-Lie algebra structure on $\mathrm{gr}^F(G)$. -/
instance instLieAlgebraIntAssociatedGraded (hF : IsStronglyCentralFiltration F) :
    LieAlgebra ℤ hF.AssociatedGraded := LieRing.instLieAlgebra
end GradedPieces
section Functoriality

variable {G H K : Type*} [Group G] [Group H] [Group K]
variable {F : ℕ → Subgroup G} {F' : ℕ → Subgroup H} {F'' : ℕ → Subgroup K}
private def gradedPieceMapAux (hF' : IsStronglyCentralFiltration F') (φ : G →* H)
    (hφ : ∀ m, (F m).map φ ≤ F' m) (m : ℕ) : ↥(F m) →* Multiplicative (hF'.GradedPiece m) where
  toFun x := Multiplicative.ofAdd (hF'.gradedSymbol m ⟨φ x, hφ m (mem_map_of_mem φ x.property)⟩)
  map_one' := by rw [← ofAdd_zero]; congr 1; rw [gradedSymbol_eq_zero_iff]; simp
  map_mul' x y := by
    rw [← ofAdd_add]; congr 1
    have hmul : (⟨φ ((x * y : ↥(F m)) : G), hφ m (mem_map_of_mem φ (x * y).property)⟩ : ↥(F' m)) =
        ⟨φ x, hφ m (mem_map_of_mem φ x.property)⟩ * ⟨φ y, hφ m (mem_map_of_mem φ y.property)⟩ := by
          ext; simp
    rw [hmul, gradedSymbol_mul]

/-- Degree-$m$ $\mathbb{Z}$-linear map $\mathrm{gr}_m(\varphi) : \mathrm{gr}_m^F(G) \to
\mathrm{gr}_m^{F'}(H)$ induced by a filtration-preserving homomorphism $\varphi : G \to H$. -/
def gradedPieceMap (hF : IsStronglyCentralFiltration F) (hF' : IsStronglyCentralFiltration F')
    (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m) (m : ℕ) :
    hF.GradedPiece m →ₗ[ℤ] hF'.GradedPiece m :=
  let _ := hF.normal_subgroupOf_succ m
  (MonoidHom.toAdditiveLeft <| QuotientGroup.lift ((F (m + 1)).subgroupOf (F m))
    (gradedPieceMapAux hF' φ hφ m) fun x hx ↦ by
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (hF'.gradedSymbol m ⟨φ x, hφ m (mem_map_of_mem φ x.property)⟩) = 1
      rw [← ofAdd_zero]; congr 1; rw [gradedSymbol_eq_zero_iff]
      exact hφ (m + 1) (mem_map_of_mem φ (mem_subgroupOf.mp hx))).toIntLinearMap

@[simp, grind =] theorem gradedPieceMap_gradedSymbol (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m)
    (m : ℕ) (x : ↥(F m)) :
    gradedPieceMap hF hF' φ hφ m (hF.gradedSymbol m x) =
      hF'.gradedSymbol m ⟨φ x, hφ m (mem_map_of_mem φ x.property)⟩ := by
  rw [gradedPieceMap, gradedSymbol_def hF m x]; rfl

/-- Naturality of $\beta^F$ under filtration-preserving homomorphisms. -/
theorem gradedPieceMap_gradedBracketBilin (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m)
    (m n : ℕ) (u : hF.GradedPiece m) (v : hF.GradedPiece n) :
    gradedPieceMap hF hF' φ hφ (m + n + 1) (hF.gradedBracketBilin m n u v) =
      hF'.gradedBracketBilin m n (gradedPieceMap hF hF' φ hφ m u)
        (gradedPieceMap hF hF' φ hφ n v) := by
  obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u
  obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective n v
  simp only [gradedBracketBilin_gradedSymbol, gradedPieceMap_gradedSymbol]
  congr 1; ext; exact map_commutatorElement φ (x : G) (y : G)

@[simp, grind =] theorem gradedPieceMap_id (hF : IsStronglyCentralFiltration F) (m : ℕ) :
    gradedPieceMap hF hF (MonoidHom.id G) (fun k ↦ by simp) m = LinearMap.id := by
  ext u; obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u; simp

/-- Composition law for `gradedPieceMap` along composable filtration-preserving homomorphisms. -/
theorem gradedPieceMap_comp (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (hF'' : IsStronglyCentralFiltration F'')
    (ψ : H →* K) (hψ : ∀ m, (F' m).map ψ ≤ F'' m)
    (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m) (m : ℕ) :
    gradedPieceMap hF hF'' (ψ.comp φ)
        (fun k ↦ by rw [← Subgroup.map_map]; exact (map_mono (hφ k)).trans (hψ k)) m =
      (gradedPieceMap hF' hF'' ψ hψ m).comp (gradedPieceMap hF hF' φ hφ m) := by
  ext u; obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u; simp

private def associatedGradedLinearMap (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m) :
    hF.AssociatedGraded →ₗ[ℤ] hF'.AssociatedGraded :=
  DirectSum.lmap fun m ↦ gradedPieceMap hF hF' φ hφ m

private lemma associatedGradedLinearMap_gradedOf (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m)
    (m : ℕ) (u : hF.GradedPiece m) :
    associatedGradedLinearMap hF hF' φ hφ (hF.gradedOf m u) =
      hF'.gradedOf m (gradedPieceMap hF hF' φ hφ m u) :=
  DirectSum.lmap_lof (fun k ↦ gradedPieceMap hF hF' φ hφ k) m u

/-- **Functoriality of Lazard's associated graded Lie ring**: a filtration-preserving
homomorphism $\varphi : G \to H$ induces a degree-preserving Lie ring homomorphism
$\mathrm{gr}(\varphi) : \mathrm{gr}^F(G) \to \mathrm{gr}^{F'}(H)$. -/
def associatedGradedLieHom (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m) :
    hF.AssociatedGraded →ₗ⁅ℤ⁆ hF'.AssociatedGraded where
  toLinearMap := associatedGradedLinearMap hF hF' φ hφ
  map_lie' {x y} := by
    simp only [LinearMap.toFun_eq_coe]
    induction x using IsStronglyCentralFiltration.induction_on with
    | zero => rw [zero_lie, map_zero, zero_lie]
    | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
    | of m u =>
      induction y using IsStronglyCentralFiltration.induction_on with
      | zero => rw [lie_zero, map_zero, lie_zero]
      | add y y' hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
      | of n v =>
        rw [gradedOf_lie_gradedOf, associatedGradedLinearMap_gradedOf,
          associatedGradedLinearMap_gradedOf, associatedGradedLinearMap_gradedOf,
          gradedOf_lie_gradedOf, gradedPieceMap_gradedBracketBilin]

/-- Definitional unfolding of
`PaperLib.Subgroup.IsStronglyCentralFiltration.associatedGradedLieHom`. -/
theorem associatedGradedLieHom_def (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m)
    (x : hF.AssociatedGraded) : associatedGradedLieHom hF hF' φ hφ x =
      DirectSum.lmap (fun m ↦ gradedPieceMap hF hF' φ hφ m) x := by
  rw [associatedGradedLieHom]; rfl

@[simp, grind =] theorem associatedGradedLieHom_gradedOf (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m)
    (m : ℕ) (u : hF.GradedPiece m) :
    associatedGradedLieHom hF hF' φ hφ (hF.gradedOf m u) =
      hF'.gradedOf m (gradedPieceMap hF hF' φ hφ m u) :=
  associatedGradedLinearMap_gradedOf hF hF' φ hφ m u

/-- Evaluation of `associatedGradedLieHom` on `gradedOf (gradedSymbol x)`. -/
@[grind =] theorem associatedGradedLieHom_gradedSymbol (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m)
    (m : ℕ) (x : ↥(F m)) :
    associatedGradedLieHom hF hF' φ hφ (hF.gradedOf m (hF.gradedSymbol m x)) =
      hF'.gradedOf m (hF'.gradedSymbol m ⟨φ x, hφ m (mem_map_of_mem φ x.property)⟩) := by
  rw [associatedGradedLieHom_gradedOf, gradedPieceMap_gradedSymbol]

/-- Identity functoriality: $\mathrm{gr}(\mathrm{id}_G) = \mathrm{id}_{\mathrm{gr}^F(G)}$. -/
@[simp] theorem associatedGradedLieHom_id (hF : IsStronglyCentralFiltration F) :
    associatedGradedLieHom hF hF (MonoidHom.id G) (fun m ↦ by simp) = LieHom.id := by
  refine LieHom.ext fun x ↦ ?_
  induction x using IsStronglyCentralFiltration.induction_on with
  | zero => rw [map_zero, map_zero]
  | of m u =>
    rw [associatedGradedLieHom_gradedOf, gradedPieceMap_id, LinearMap.id_apply, LieHom.id_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Composition functoriality: $\mathrm{gr}(\psi \circ \varphi) = \mathrm{gr}(\psi) \circ
\mathrm{gr}(\varphi)$ for composable filtration-preserving group homomorphisms. -/
theorem associatedGradedLieHom_comp (hF : IsStronglyCentralFiltration F)
    (hF' : IsStronglyCentralFiltration F') (hF'' : IsStronglyCentralFiltration F'')
    (ψ : H →* K) (hψ : ∀ m, (F' m).map ψ ≤ F'' m)
    (φ : G →* H) (hφ : ∀ m, (F m).map φ ≤ F' m) :
    associatedGradedLieHom hF hF'' (ψ.comp φ)
        (fun k ↦ by rw [← Subgroup.map_map]; exact (map_mono (hφ k)).trans (hψ k)) =
      (associatedGradedLieHom hF' hF'' ψ hψ).comp (associatedGradedLieHom hF hF' φ hφ) := by
  refine LieHom.ext fun x ↦ ?_
  induction x using IsStronglyCentralFiltration.induction_on with
  | zero => rw [map_zero, map_zero]
  | of m u =>
    rw [associatedGradedLieHom_gradedOf, LieHom.comp_apply, associatedGradedLieHom_gradedOf,
      associatedGradedLieHom_gradedOf, gradedPieceMap_comp, LinearMap.comp_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
end Functoriality
end PaperLib.Subgroup.IsStronglyCentralFiltration

/-! ### 4. Lower Central Lie Ring, Characterizations, and $D_4$ Witness -/
namespace Group

/-- Canonical lower central Lie ring $\mathcal{L}(G) = \bigoplus_{m \ge 0} (\gamma_m(G) /
\gamma_{m + 1}(G))_{\mathrm{add}}$. -/
@[expose] def LowerCentralLieRing (G : Type*) [Group G] : Type _ :=
  (isStronglyCentralFiltration_lowerCentralSeries (G := G)).AssociatedGraded

/-- Definitional unfolding of `Group.LowerCentralLieRing`. -/
theorem lowerCentralLieRing_def (G : Type*) [Group G] : LowerCentralLieRing G =
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).AssociatedGraded := rfl

/-- Additive abelian group structure on `Group.LowerCentralLieRing G`. -/
instance instAddCommGroupLowerCentralLieRing (G : Type*) [Group G] :
    AddCommGroup (LowerCentralLieRing G) :=
  inferInstanceAs
    (AddCommGroup (isStronglyCentralFiltration_lowerCentralSeries (G := G)).AssociatedGraded)

/-- Lie ring structure on `Group.LowerCentralLieRing G`. -/
instance instLieRingLowerCentralLieRing (G : Type*) [Group G] : LieRing (LowerCentralLieRing G) :=
  inferInstanceAs
    (LieRing (isStronglyCentralFiltration_lowerCentralSeries (G := G)).AssociatedGraded)

/-- Canonical $\mathbb{Z}$-Lie algebra structure on `Group.LowerCentralLieRing G`. -/
instance instLieAlgebraIntLowerCentralLieRing (G : Type*) [Group G] :
    LieAlgebra ℤ (LowerCentralLieRing G) := LieRing.instLieAlgebra

/-- Canonical homogeneous additive inclusion $\iota_m^\gamma : \mathrm{gr}_m^\gamma(G)
\hookrightarrow \mathcal{L}(G)$. -/
def lowerCentralLieOf (G : Type*) [Group G] (m : ℕ) :
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m →+
      LowerCentralLieRing G :=
  (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedOf m

/-- Definitional unfolding of `Group.lowerCentralLieOf`. -/
theorem lowerCentralLieOf_def (G : Type*) [Group G] (m : ℕ) :
    lowerCentralLieOf G m = (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedOf m :=
  by rw [lowerCentralLieOf]

/-- Injectivity of `Group.lowerCentralLieOf`. -/
theorem lowerCentralLieOf_injective (G : Type*) [Group G] (m : ℕ) :
    Function.Injective (lowerCentralLieOf G m) :=
  (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedOf_injective m

@[simp, grind =] theorem lowerCentralLieOf_lie (G : Type*) [Group G] (m n : ℕ)
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries m))
    (y : ↥((⊤ : Subgroup G).lowerCentralSeries n)) :
    ⁅lowerCentralLieOf G m
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m x),
      lowerCentralLieOf G n
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol n y)⁆ =
      lowerCentralLieOf G (m + n + 1)
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol (m + n + 1)
          ⟨⁅(x : G), (y : G)⁆,
            (isStronglyCentralFiltration_lowerCentralSeries (G := G)).commutatorElement_mem_add_one
              x.property y.property⟩) :=
  (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedOf_gradedSymbol_lie m n x y

private def lowerCentralQuotientZeroMulEquiv (G : Type*) [Group G] :
    let _ := (isStronglyCentralFiltration_lowerCentralSeries
      (G := G)).commGroupQuotientSubgroupOfSucc 0
    (↥((⊤ : Subgroup G).lowerCentralSeries 0) ⧸ ((⊤ : Subgroup G).lowerCentralSeries 1).subgroupOf
      ((⊤ : Subgroup G).lowerCentralSeries 0)) ≃* Group.Abelianization G := by
  let N0 := (⊤ : Subgroup G).lowerCentralSeries 0; let N1 := (⊤ : Subgroup G).lowerCentralSeries 1
  let _ : CommGroup (↥N0 ⧸ N1.subgroupOf N0) :=
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).commGroupQuotientSubgroupOfSucc 0
  let toAb : (↥N0 ⧸ N1.subgroupOf N0) →* Group.Abelianization G :=
    QuotientGroup.lift _ ((Group.Abelianization.of (G := G)).comp N0.subtype) fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, coe_subtype, ← MonoidHom.mem_ker,
        Group.Abelianization.ker_of]
      exact mem_subgroupOf.mp hx
  let fromAb : Group.Abelianization G →* (↥N0 ⧸ N1.subgroupOf N0) :=
    Group.Abelianization.lift
      { toFun := fun g ↦ QuotientGroup.mk ⟨g, by simp [N0]⟩, map_one' := rfl,
        map_mul' := fun _ _ ↦ rfl }
  refine { toAb with invFun := fromAb, left_inv := fun q ↦ ?_, right_inv := fun q ↦ ?_ }
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change fromAb (Group.Abelianization.of (x : G)) = QuotientGroup.mk x
    rw [Group.Abelianization.lift_apply_of]; rfl
  · exact QuotientGroup.induction_on q fun g ↦ by
      change toAb (fromAb (Group.Abelianization.of g)) = Group.Abelianization.of g
      rw [Group.Abelianization.lift_apply_of]; rfl

/-- Canonical $\mathbb{Z}$-linear isomorphism identifying $\mathrm{gr}_0^\gamma(G)$ with $(G /
[G, G])_{\mathrm{add}}$. -/
def lowerCentralGradedPieceZeroEquiv (G : Type*) [Group G] :
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece 0 ≃ₗ[ℤ]
      Additive (Group.Abelianization G) :=
  let _ := (isStronglyCentralFiltration_lowerCentralSeries
    (G := G)).commGroupQuotientSubgroupOfSucc 0
  (lowerCentralQuotientZeroMulEquiv G).toAdditive.toIntLinearEquiv

@[simp, grind =] theorem lowerCentralGradedPieceZeroEquiv_gradedSymbol (G : Type*) [Group G]
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries 0)) :
    lowerCentralGradedPieceZeroEquiv G
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 0 x) =
      Additive.ofMul (Group.Abelianization.of (x : G)) := by
  rw [lowerCentralGradedPieceZeroEquiv, IsStronglyCentralFiltration.gradedSymbol_def]; rfl

@[simp, grind =] theorem lowerCentralGradedPieceZeroEquiv_symm_of (G : Type*) [Group G] (g : G) :
    (lowerCentralGradedPieceZeroEquiv G).symm (Additive.ofMul (Group.Abelianization.of g)) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 0 ⟨g, by simp⟩ := by
  rw [lowerCentralGradedPieceZeroEquiv, IsStronglyCentralFiltration.gradedSymbol_def]; rfl

private lemma lowerCentralSeries_eq_one_of_one_eq_two {G : Type*} [Group G]
    (h12 : (⊤ : Subgroup G).lowerCentralSeries 1 = (⊤ : Subgroup G).lowerCentralSeries 2)
    {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : Subgroup G).lowerCentralSeries k = (⊤ : Subgroup G).lowerCentralSeries 1 :=
  Nat.le_induction rfl (fun _ _ ih ↦ by
    rw [lowerCentralSeries_succ, ih, ← lowerCentralSeries_succ, h12.symm]) k hk

/-- A nilpotent group $G$ is commutative iff every positive-degree piece
$\mathrm{gr}_m^\gamma(G)$ ($m \ge 1$) is trivial. -/
theorem isMulCommutative_iff_forall_subsingleton_lowerCentralGradedPiece
    (G : Type*) [Group G] [IsNilpotent G] :
    IsMulCommutative G ↔ ∀ m ≥ 1, Subsingleton
      ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m) := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  refine ⟨fun hcomm m hm ↦ ?_, fun hall ↦ ?_⟩
  · rw [hF.subsingleton_gradedPiece_iff]
    have h1 := lowerCentralSeries_one_eq_bot_iff.mpr hcomm
    exact (le_bot_iff.mp (((⊤ : Subgroup G).lowerCentralSeries_antitone hm).trans_eq h1)).trans
      (le_bot_iff.mp (((⊤ : Subgroup G).lowerCentralSeries_antitone
        (by omega : 1 ≤ m + 1)).trans_eq h1)).symm
  · have h12 := (hF.subsingleton_gradedPiece_iff 1).mp (hall 1 le_rfl)
    obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.mp ‹IsNilpotent G›
    rw [← lowerCentralSeries_one_eq_bot_iff]
    exact (lowerCentralSeries_eq_one_of_one_eq_two h12 (by omega : 1 ≤ n + 1)).symm.trans
      (le_bot_iff.mp (((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ n)).trans_eq hn))

/-- A nilpotent group $G$ is commutative iff its degree-$1$ lower central graded piece
$\mathrm{gr}_1^\gamma(G)$ is trivial. -/
theorem isMulCommutative_iff_subsingleton_lowerCentralGradedPiece_one
    (G : Type*) [Group G] [IsNilpotent G] :
    IsMulCommutative G ↔
      Subsingleton ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece 1) :=
  ⟨fun hcomm ↦ (isMulCommutative_iff_forall_subsingleton_lowerCentralGradedPiece G).mp
    hcomm 1 le_rfl, fun h1 ↦ by
    have h12 := ((isStronglyCentralFiltration_lowerCentralSeries
      (G := G)).subsingleton_gradedPiece_iff 1).mp h1
    obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.mp ‹IsNilpotent G›
    rw [← lowerCentralSeries_one_eq_bot_iff]
    exact (lowerCentralSeries_eq_one_of_one_eq_two h12 (by omega : 1 ≤ n + 1)).symm.trans
      (le_bot_iff.mp (((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ n)).trans_eq hn))⟩

/-- On a commutative group $G$, the Lie bracket on `Group.LowerCentralLieRing G` vanishes. -/
@[simp] theorem lie_eq_zero_lowerCentralLieRing_of_isMulCommutative (G : Type*) [Group G]
    [IsMulCommutative G] (x y : LowerCentralLieRing G) : ⁅x, y⁆ = 0 := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  let x' : hF.AssociatedGraded := x; let y' : hF.AssociatedGraded := y
  change (⁅x', y'⁆ : hF.AssociatedGraded) = 0
  induction x' using IsStronglyCentralFiltration.induction_on with
  | zero => rw [zero_lie]
  | add a b ha hb => rw [add_lie, ha, hb, add_zero]
  | of m u =>
    induction y' using IsStronglyCentralFiltration.induction_on with
    | zero => rw [lie_zero]
    | add a b ha hb => rw [lie_add, ha, hb, add_zero]
    | of n v =>
      rw [hF.gradedOf_lie_gradedOf]
      have hsub := (isMulCommutative_iff_forall_subsingleton_lowerCentralGradedPiece G).mp
        inferInstance (m + n + 1) (by omega)
      rw [hsub.elim (hF.gradedBracketBilin m n u v) 0, map_zero]

/-- A group $G$ is perfect iff every homogeneous piece $\mathrm{gr}_m^\gamma(G)$ ($m \ge 0$) is
trivial. -/
theorem isPerfect_iff_forall_subsingleton_lowerCentralGradedPiece (G : Type*) [Group G] :
    IsPerfect G ↔
      ∀ m, Subsingleton ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m) :=
  by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  refine ⟨fun hperf m ↦ ?_, fun hall ↦ ?_⟩
  · rw [hF.subsingleton_gradedPiece_iff]
    have _ : IsPerfect (⊤ : Subgroup G) := IsPerfect.top_iff.mpr hperf
    rw [IsPerfect.lowerCentralSeries_eq_top (⊤ : Subgroup G) m,
      IsPerfect.lowerCentralSeries_eq_top (⊤ : Subgroup G) (m + 1)]
  · have h01 := (hF.subsingleton_gradedPiece_iff 0).mp (hall 0)
    rw [lowerCentralSeries_zero, top_lowerCentralSeries_one] at h01
    exact isPerfect_def.mpr h01.symm

/-- A group $G$ is perfect iff its lower central Lie ring $\mathcal{L}(G)$ vanishes. -/
theorem isPerfect_iff_subsingleton_lowerCentralLieRing (G : Type*) [Group G] :
    IsPerfect G ↔ Subsingleton (LowerCentralLieRing G) :=
  (isPerfect_iff_forall_subsingleton_lowerCentralGradedPiece G).trans
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).subsingleton_associatedGraded_iff.symm
end Group
namespace DihedralGroup

/-- In $D_4$ of order $8$, all lower central graded pieces $\mathrm{gr}_m^\gamma(D_4)$ vanish for
$m \ge 2$. -/
theorem subsingleton_lowerCentralGradedPiece_four {m : ℕ} (hm : 2 ≤ m) : Subsingleton
      ((isStronglyCentralFiltration_lowerCentralSeries (G := DihedralGroup 4)).GradedPiece m) := by
  rw [(isStronglyCentralFiltration_lowerCentralSeries
    (G := DihedralGroup 4)).subsingleton_gradedPiece_iff]
  exact (le_bot_iff.mp (((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries_antitone hm).trans_eq
    lowerCentralSeries_two_four_eq_bot)).trans
    (le_bot_iff.mp (((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries_antitone
      (by omega : 2 ≤ m + 1)).trans_eq lowerCentralSeries_two_four_eq_bot)).symm

/-- Proof that $r^2 \in \gamma_1(D_4) = [D_4, D_4]$ in `DihedralGroup 4`. -/
theorem r_two_mem_lowerCentralSeries_one_four :
    r (2 : ZMod 4) ∈ (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 := by
  have hcomm : ⁅sr (0 : ZMod 4), r (1 : ZMod 4)⁆ = r (2 : ZMod 4) := by decide
  rw [← hcomm, top_lowerCentralSeries_one, _root_.commutator_def]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

/-- Explicit Lie bracket evaluation in $\mathcal{L}(D_4)$:
$[\iota_0^\gamma(\sigma_0^\gamma(\mathrm{sr}(0))),
\iota_0^\gamma(\sigma_0^\gamma(\mathrm{r}(1)))] =
\iota_1^\gamma(\sigma_1^\gamma(\mathrm{r}(2)))$. -/
theorem lowerCentralLieRing_bracket_sr_r_four : ⁅Group.lowerCentralLieOf (DihedralGroup 4) 0
        ((isStronglyCentralFiltration_lowerCentralSeries
          (G := DihedralGroup 4)).gradedSymbol 0 ⟨sr 0, by simp⟩),
      Group.lowerCentralLieOf (DihedralGroup 4) 0
        ((isStronglyCentralFiltration_lowerCentralSeries
          (G := DihedralGroup 4)).gradedSymbol 0 ⟨r 1, by simp⟩)⁆ =
      Group.lowerCentralLieOf (DihedralGroup 4) 1
        ((isStronglyCentralFiltration_lowerCentralSeries
          (G := DihedralGroup 4)).gradedSymbol 1 ⟨r 2, r_two_mem_lowerCentralSeries_one_four⟩) := by
  rw [Group.lowerCentralLieOf_lie]; congr 1

/-- Non-vacuity witness in $\mathcal{L}(D_4)$: the Lie bracket of the degree-$0$ symbols of
$\mathrm{sr}(0)$ and $\mathrm{r}(1)$ in `Group.LowerCentralLieRing (DihedralGroup 4)` is nonzero. -/
theorem lowerCentralLieRing_bracket_sr_r_four_ne_zero : ⁅Group.lowerCentralLieOf (DihedralGroup 4) 0
        ((isStronglyCentralFiltration_lowerCentralSeries
          (G := DihedralGroup 4)).gradedSymbol 0 ⟨sr 0, by simp⟩),
      Group.lowerCentralLieOf (DihedralGroup 4) 0
        ((isStronglyCentralFiltration_lowerCentralSeries
          (G := DihedralGroup 4)).gradedSymbol 0 ⟨r 1, by simp⟩)⁆ ≠ 0 := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := DihedralGroup 4)
  rw [lowerCentralLieRing_bracket_sr_r_four]; intro hzero
  have hsym_zero : hF.gradedSymbol 1 ⟨r 2, r_two_mem_lowerCentralSeries_one_four⟩ = 0 :=
    Group.lowerCentralLieOf_injective (DihedralGroup 4) 1 (hzero.trans (map_zero _).symm)
  have hmem2 : r (2 : ZMod 4) ∈ (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 2 :=
    (hF.gradedSymbol_eq_zero_iff 1 ⟨r 2, r_two_mem_lowerCentralSeries_one_four⟩).mp hsym_zero
  rw [lowerCentralSeries_two_four_eq_bot, mem_bot] at hmem2
  exact (by decide : r (2 : ZMod 4) ≠ 1) hmem2

/-- Nontriviality instance on `Group.LowerCentralLieRing (DihedralGroup 4)`. -/
instance instNontrivialLowerCentralLieRingFour :
    Nontrivial (Group.LowerCentralLieRing (DihedralGroup 4)) :=
  ⟨⟨_, 0, lowerCentralLieRing_bracket_sr_r_four_ne_zero⟩⟩
end DihedralGroup


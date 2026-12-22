module

public import PaperLib.Algebra.Quandle.EnvelopingGroup
public import PaperLib.Algebra.Quandle.YangBaxter
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Finsupp.Ext
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Rack and Quandle Second Homology and Eisermann's Theorem

Building on `PaperLib.Algebra.Quandle.EnvelopingGroup` and
`PaperLib.Algebra.Quandle.YangBaxter`, this module develops the rack and quandle chain
complexes in degrees $1$--$3$ under the left-action convention, defines the second quandle homology
group $H_2^{\mathrm{Q}}(Q)$ together with functoriality and the canonical Kronecker pairing with
$H^2_{\mathrm{Q}}(Q, A)$, proves Eisermann's formula expressing $H_2^{\mathrm{Q}}(Q)$ in terms
of the abelianizations of orbit stabilizer intersections in the kernel of the augmentation on
`Rack.EnvelGroup Q`, and verifies nontrivial and trivial concrete examples.

## Main declarations

- `Rack.rackBoundaryTwo`, `Rack.rackBoundaryThree`, `Rack.rackBoundaryTwo_comp_rackBoundaryThree`:
  rack boundary operators $\partial_2^{\mathrm{R}}$ and $\partial_3^{\mathrm{R}}$ and the chain
  identity $\partial_2^{\mathrm{R}} \circ \partial_3^{\mathrm{R}} = 0$.
- `Quandle.degenSubmoduleTwo`, `Quandle.degenSubmoduleThree`, `Quandle.quandleChainTwo`,
  `Quandle.quandleChainThree`, `Quandle.quandleBoundaryTwo`, `Quandle.quandleBoundaryThree`,
  `Quandle.quandleBoundaryTwo_comp_quandleBoundaryThree`: degenerate submodules, quandle chain
  quotients $C_2^{\mathrm{Q}}(Q)$ and $C_3^{\mathrm{Q}}(Q)$, and induced boundary maps.
- `Quandle.quandleTwoCycles`, `Quandle.quandleTwoBoundaries`, `Quandle.SecondHomology`,
  `Quandle.secondHomologyMk`, `Quandle.SecondHomology.map`, `Quandle.SecondHomology.mapEquiv`:
  quandle $2$-cycles, $2$-boundaries, the second homology group $H_2^{\mathrm{Q}}(Q)$, and
  functoriality.
- `Quandle.secondHomologyPairing`: canonical pairing $H^2_{\mathrm{Q}}(Q, A) \to+
  (H_2^{\mathrm{Q}}(Q) \to+ A)$ with `Quandle.QuandleH2`.
- `Rack.envelStabilizer`, `Quandle.eisermannSecondHomologyEquiv`,
  `Quandle.eisermannSecondHomologyEquivPi`, `Rack.IsConnected.eisermannSecondHomologyEquiv`:
  Eisermann's theorem identifying $H_2^{\mathrm{Q}}(Q)$ with the direct sum over
  $\mathrm{Inn}(Q)$-orbits of the abelianized stabilizers in
  $\ker(\varepsilon : \mathrm{Env}(Q) \to \mathbb{Z})$.
- `Quandle.secondHomologyTrivialEquiv`, `Quandle.secondHomologyTrivialFinTwoEquiv`,
  `Quandle.instNontrivialSecondHomologyTrivialFinTwo`,
  `Quandle.instSubsingletonSecondHomologyOfSubsingleton`,
  `Quandle.instSubsingletonSecondHomologyTrivialUnit`,
  `Quandle.instNontrivialSecondHomologyDihedralFour`: concrete homology computations and witnesses.

## References

* Adrien Clément, *Structure groups and second homology groups of linear Alexander quandles*,
  arXiv:2510.00830 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Quandles DirectSum

private theorem lift_single {α M : Type*} [AddCommGroup M] (f : α → M) (a : α) (k : ℤ) :
    Finsupp.lift M ℤ α f (Finsupp.single a k) = k • f a := by
  rw [Finsupp.lift_apply]; exact Finsupp.sum_single_index (zero_smul ℤ _)

/-! ### Rack and Quandle Chain Complexes -/

namespace Rack
section ChainComplex
variable (R : Type*) [Rack R]

/-- The rack $2$-boundary map $\partial_2^{\mathrm{R}} : \mathbb{Z}[R \times R] \to \mathbb{Z}[R]$
sending $(x, y) \mapsto (x \triangleright y) - y$. -/
noncomputable def rackBoundaryTwo : (R × R →₀ ℤ) →ₗ[ℤ] (R →₀ ℤ) :=
  Finsupp.lift (R →₀ ℤ) ℤ (R × R) fun p ↦
    Finsupp.single (p.1 ◃ p.2) (1 : ℤ) - Finsupp.single p.2 (1 : ℤ)

/-- Definitional unfolding of `Rack.rackBoundaryTwo`. -/
theorem rackBoundaryTwo_def :
    rackBoundaryTwo R = Finsupp.lift (R →₀ ℤ) ℤ (R × R) fun p ↦
      Finsupp.single (p.1 ◃ p.2) (1 : ℤ) - Finsupp.single p.2 (1 : ℤ) := by rfl

variable {R} in
/-- Evaluation of `Rack.rackBoundaryTwo R` on `Finsupp.single p c`. -/
@[simp, grind =]
theorem rackBoundaryTwo_single (p : R × R) (c : ℤ) :
    rackBoundaryTwo R (Finsupp.single p c) =
      Finsupp.single (p.1 ◃ p.2) c - Finsupp.single p.2 c := by
  rw [rackBoundaryTwo, lift_single]; simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The rack $3$-boundary map
$\partial_3^{\mathrm{R}} : \mathbb{Z}[R \times R \times R] \to \mathbb{Z}[R \times R]$ sending
$(x, y, z) \mapsto (x, y \triangleright z) + (y, z) - (x \triangleright y, x \triangleright z) -
(x, z)$. -/
noncomputable def rackBoundaryThree : (R × R × R →₀ ℤ) →ₗ[ℤ] (R × R →₀ ℤ) :=
  Finsupp.lift (R × R →₀ ℤ) ℤ (R × R × R) fun t ↦
    Finsupp.single (t.1, t.2.1 ◃ t.2.2) (1 : ℤ) + Finsupp.single (t.2.1, t.2.2) (1 : ℤ) -
      Finsupp.single (t.1 ◃ t.2.1, t.1 ◃ t.2.2) (1 : ℤ) - Finsupp.single (t.1, t.2.2) (1 : ℤ)

/-- Definitional unfolding of `Rack.rackBoundaryThree`. -/
theorem rackBoundaryThree_def :
    rackBoundaryThree R = Finsupp.lift (R × R →₀ ℤ) ℤ (R × R × R) fun t ↦
      Finsupp.single (t.1, t.2.1 ◃ t.2.2) (1 : ℤ) + Finsupp.single (t.2.1, t.2.2) (1 : ℤ) -
        Finsupp.single (t.1 ◃ t.2.1, t.1 ◃ t.2.2) (1 : ℤ) -
        Finsupp.single (t.1, t.2.2) (1 : ℤ) := by rfl

variable {R} in
/-- Evaluation of `Rack.rackBoundaryThree R` on `Finsupp.single t c`. -/
@[simp, grind =]
theorem rackBoundaryThree_single (t : R × R × R) (c : ℤ) :
    rackBoundaryThree R (Finsupp.single t c) =
      Finsupp.single (t.1, t.2.1 ◃ t.2.2) c + Finsupp.single (t.2.1, t.2.2) c -
        Finsupp.single (t.1 ◃ t.2.1, t.1 ◃ t.2.2) c - Finsupp.single (t.1, t.2.2) c := by
  rw [rackBoundaryThree, lift_single]
  simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The rack chain complex identity $\partial_2^{\mathrm{R}} \circ \partial_3^{\mathrm{R}} = 0$. -/
theorem rackBoundaryTwo_comp_rackBoundaryThree :
    (rackBoundaryTwo R).comp (rackBoundaryThree R) = 0 := by
  classical
  ext ⟨x, y, z⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    rackBoundaryThree_single, map_sub, map_add, rackBoundaryTwo_single]
  rw [Shelf.self_distrib]; abel_nf

variable {R} in
/-- Pointwise form of `Rack.rackBoundaryTwo_comp_rackBoundaryThree`. -/
@[simp]
theorem rackBoundaryTwo_rackBoundaryThree (c : R × R × R →₀ ℤ) :
    rackBoundaryTwo R (rackBoundaryThree R c) = 0 :=
  LinearMap.congr_fun (rackBoundaryTwo_comp_rackBoundaryThree R) c

end ChainComplex
end Rack

namespace Quandle
section ChainComplex
section DegenerateChains
variable (Q : Type*)

/-- Submodule $C_2^{\mathrm{D}}(Q) \le \mathbb{Z}[Q \times Q]$ of degenerate $2$-chains, spanned
by diagonal elements $(x, x)$ for $x \in Q$. -/
noncomputable def degenSubmoduleTwo : Submodule ℤ (Q × Q →₀ ℤ) :=
  Submodule.span ℤ (Set.range fun x : Q ↦ Finsupp.single (x, x) (1 : ℤ))

/-- Definitional unfolding of `Quandle.degenSubmoduleTwo`. -/
theorem degenSubmoduleTwo_def :
    degenSubmoduleTwo Q =
      Submodule.span ℤ (Set.range fun x : Q ↦ Finsupp.single (x, x) (1 : ℤ)) := by rfl

variable {Q} in
/-- Every diagonal generator `Finsupp.single (x, x) c` belongs to `Quandle.degenSubmoduleTwo Q`. -/
@[simp]
theorem single_diag_mem_degenSubmoduleTwo (x : Q) (c : ℤ) :
    Finsupp.single (x, x) c ∈ degenSubmoduleTwo Q := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    Submodule.smul_mem (degenSubmoduleTwo Q) c (Submodule.subset_span ⟨x, rfl⟩)

/-- Submodule $C_3^{\mathrm{D}}(Q) \le \mathbb{Z}[Q \times Q \times Q]$ of degenerate $3$-chains,
spanned by $(x, y, z)$ with $x = y$ or $y = z$. -/
noncomputable def degenSubmoduleThree : Submodule ℤ (Q × Q × Q →₀ ℤ) :=
  Submodule.span ℤ
    { v : Q × Q × Q →₀ ℤ | ∃ x y z : Q, (x = y ∨ y = z) ∧ v = Finsupp.single (x, y, z) (1 : ℤ) }

/-- Definitional unfolding of `Quandle.degenSubmoduleThree`. -/
theorem degenSubmoduleThree_def :
    degenSubmoduleThree Q = Submodule.span ℤ
      { v : Q × Q × Q →₀ ℤ |
        ∃ x y z : Q, (x = y ∨ y = z) ∧ v = Finsupp.single (x, y, z) (1 : ℤ) } := by rfl

variable {Q} in
/-- Every degenerate basis triple `Finsupp.single (x, y, z) c` with `x = y ∨ y = z` belongs to
`Quandle.degenSubmoduleThree Q`. -/
theorem single_mem_degenSubmoduleThree {x y z : Q} (h : x = y ∨ y = z) (c : ℤ) :
    Finsupp.single (x, y, z) c ∈ degenSubmoduleThree Q := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    Submodule.smul_mem (degenSubmoduleThree Q) c (Submodule.subset_span ⟨x, y, z, h, rfl⟩)

/-- The quandle $2$-chain module $C_2^{\mathrm{Q}}(Q) = \mathbb{Z}[Q \times Q] /
C_2^{\mathrm{D}}(Q)$. -/
noncomputable abbrev quandleChainTwo : Type _ := (Q × Q →₀ ℤ) ⧸ degenSubmoduleTwo Q

/-- Canonical quotient map $\mathbb{Z}[Q \times Q] \to_{\mathbb{Z}} C_2^{\mathrm{Q}}(Q)$. -/
noncomputable def quandleChainTwoMk : (Q × Q →₀ ℤ) →ₗ[ℤ] quandleChainTwo Q :=
  (degenSubmoduleTwo Q).mkQ

/-- Definitional unfolding of `Quandle.quandleChainTwoMk`. -/
theorem quandleChainTwoMk_def : quandleChainTwoMk Q = (degenSubmoduleTwo Q).mkQ := by rfl

/-- `Quandle.quandleChainTwoMk Q` is surjective onto `Quandle.quandleChainTwo Q`. -/
theorem quandleChainTwoMk_surjective : Function.Surjective (quandleChainTwoMk Q) :=
  Submodule.mkQ_surjective (degenSubmoduleTwo Q)

/-- An element `c : Q × Q →₀ ℤ` vanishes in `Quandle.quandleChainTwo Q` iff it lies in
`Quandle.degenSubmoduleTwo Q`. -/
@[simp]
theorem quandleChainTwoMk_eq_zero_iff {c : Q × Q →₀ ℤ} :
    quandleChainTwoMk Q c = 0 ↔ c ∈ degenSubmoduleTwo Q :=
  Submodule.Quotient.mk_eq_zero (degenSubmoduleTwo Q)

variable {Q} in
/-- Diagonal generators vanish in `Quandle.quandleChainTwo Q`. -/
@[simp]
theorem quandleChainTwoMk_single_diag (x : Q) (c : ℤ) :
    quandleChainTwoMk Q (Finsupp.single (x, x) c) = 0 :=
  (quandleChainTwoMk_eq_zero_iff Q).mpr (single_diag_mem_degenSubmoduleTwo x c)

variable {Q} in
/-- Two `ℤ`-linear maps out of `Quandle.quandleChainTwo Q` agree iff they agree on all
`quandleChainTwoMk Q (Finsupp.single p 1)`. -/
@[ext]
theorem quandleChainTwo_linearMap_ext {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : quandleChainTwo Q →ₗ[ℤ] M}
    (h : ∀ p : Q × Q,
      f (quandleChainTwoMk Q (Finsupp.single p 1)) =
        g (quandleChainTwoMk Q (Finsupp.single p 1))) : f = g := by
  apply Submodule.linearMap_qext; ext p; exact h p

variable {Q} in
/-- Two additive homomorphisms out of `Quandle.quandleChainTwo Q` agree iff they agree on all
`quandleChainTwoMk Q (Finsupp.single p 1)`. -/
theorem quandleChainTwo_addMonoidHom_ext {A : Type*} [AddCommGroup A]
    {f g : quandleChainTwo Q →+ A}
    (h : ∀ p : Q × Q,
      f (quandleChainTwoMk Q (Finsupp.single p 1)) =
        g (quandleChainTwoMk Q (Finsupp.single p 1))) : f = g :=
  AddMonoidHom.ext fun x ↦ LinearMap.congr_fun
    (quandleChainTwo_linearMap_ext (f := f.toIntLinearMap) (g := g.toIntLinearMap) h) x

/-- The quandle $3$-chain module $C_3^{\mathrm{Q}}(Q) = \mathbb{Z}[Q \times Q \times Q] /
C_3^{\mathrm{D}}(Q)$. -/
noncomputable abbrev quandleChainThree : Type _ := (Q × Q × Q →₀ ℤ) ⧸ degenSubmoduleThree Q

/-- Canonical quotient map $\mathbb{Z}[Q \times Q \times Q] \to_{\mathbb{Z}}
C_3^{\mathrm{Q}}(Q)$. -/
noncomputable def quandleChainThreeMk : (Q × Q × Q →₀ ℤ) →ₗ[ℤ] quandleChainThree Q :=
  (degenSubmoduleThree Q).mkQ

/-- Definitional unfolding of `Quandle.quandleChainThreeMk`. -/
theorem quandleChainThreeMk_def : quandleChainThreeMk Q = (degenSubmoduleThree Q).mkQ := by rfl

/-- `Quandle.quandleChainThreeMk Q` is surjective onto `Quandle.quandleChainThree Q`. -/
theorem quandleChainThreeMk_surjective : Function.Surjective (quandleChainThreeMk Q) :=
  Submodule.mkQ_surjective (degenSubmoduleThree Q)

/-- An element `c : Q × Q × Q →₀ ℤ` vanishes in `Quandle.quandleChainThree Q` iff it lies in
`Quandle.degenSubmoduleThree Q`. -/
@[simp]
theorem quandleChainThreeMk_eq_zero_iff {c : Q × Q × Q →₀ ℤ} :
    quandleChainThreeMk Q c = 0 ↔ c ∈ degenSubmoduleThree Q :=
  Submodule.Quotient.mk_eq_zero (degenSubmoduleThree Q)

variable {Q} in
/-- Degenerate basis triples with `x = y ∨ y = z` vanish in `Quandle.quandleChainThree Q`. -/
theorem quandleChainThreeMk_single_eq_zero {x y z : Q} (h : x = y ∨ y = z) (c : ℤ) :
    quandleChainThreeMk Q (Finsupp.single (x, y, z) c) = 0 :=
  (quandleChainThreeMk_eq_zero_iff Q).mpr (single_mem_degenSubmoduleThree h c)

end DegenerateChains

variable (Q : Type*) [Quandle Q]

/-- Every degenerate $2$-chain lies in the kernel of `Rack.rackBoundaryTwo Q`. -/
theorem degenSubmoduleTwo_le_ker_rackBoundaryTwo :
    degenSubmoduleTwo Q ≤ LinearMap.ker (Rack.rackBoundaryTwo Q) := by
  rw [degenSubmoduleTwo, Submodule.span_le]; rintro _ ⟨x, rfl⟩; simp [LinearMap.mem_ker]

/-- The rack $3$-boundary map sends `Quandle.degenSubmoduleThree Q` into
`Quandle.degenSubmoduleTwo Q`. -/
theorem degenSubmoduleThree_le_comap_rackBoundaryThree :
    degenSubmoduleThree Q ≤ Submodule.comap (Rack.rackBoundaryThree Q) (degenSubmoduleTwo Q) := by
  rw [degenSubmoduleThree, Submodule.span_le]; rintro _ ⟨x, y, z, hxy | hyz, rfl⟩
  · subst hxy; simp only [SetLike.mem_coe, Submodule.mem_comap, Rack.rackBoundaryThree_single, fix]
    rw [show Finsupp.single (x, x ◃ z) (1 : ℤ) + Finsupp.single (x, z) 1 -
      Finsupp.single (x, x ◃ z) 1 - Finsupp.single (x, z) 1 = 0 by abel]
    exact Submodule.zero_mem _
  · subst hyz; simp only [SetLike.mem_coe, Submodule.mem_comap, Rack.rackBoundaryThree_single, fix]
    rw [show Finsupp.single (x, y) (1 : ℤ) + Finsupp.single (y, y) 1 -
      Finsupp.single (x ◃ y, x ◃ y) 1 - Finsupp.single (x, y) 1 =
      Finsupp.single (y, y) 1 - Finsupp.single (x ◃ y, x ◃ y) 1 by abel]
    exact Submodule.sub_mem _ (single_diag_mem_degenSubmoduleTwo y 1)
      (single_diag_mem_degenSubmoduleTwo (x ◃ y) 1)

/-- The induced quandle $2$-boundary map
$\partial_2^{\mathrm{Q}} : C_2^{\mathrm{Q}}(Q) \to_{\mathbb{Z}} \mathbb{Z}[Q]$. -/
noncomputable def quandleBoundaryTwo : quandleChainTwo Q →ₗ[ℤ] (Q →₀ ℤ) :=
  (degenSubmoduleTwo Q).liftQ (Rack.rackBoundaryTwo Q) (degenSubmoduleTwo_le_ker_rackBoundaryTwo Q)

/-- Definitional unfolding of `Quandle.quandleBoundaryTwo`. -/
theorem quandleBoundaryTwo_def :
    quandleBoundaryTwo Q = (degenSubmoduleTwo Q).liftQ (Rack.rackBoundaryTwo Q)
      (degenSubmoduleTwo_le_ker_rackBoundaryTwo Q) := by rfl

/-- Evaluation of `Quandle.quandleBoundaryTwo Q` on a representative chain. -/
@[simp, grind =]
theorem quandleBoundaryTwo_mk (c : Q × Q →₀ ℤ) :
    quandleBoundaryTwo Q (quandleChainTwoMk Q c) = Rack.rackBoundaryTwo Q c := by rfl

/-- The induced quandle $3$-boundary map
$\partial_3^{\mathrm{Q}} : C_3^{\mathrm{Q}}(Q) \to_{\mathbb{Z}} C_2^{\mathrm{Q}}(Q)$. -/
noncomputable def quandleBoundaryThree : quandleChainThree Q →ₗ[ℤ] quandleChainTwo Q :=
  (degenSubmoduleThree Q).mapQ (degenSubmoduleTwo Q) (Rack.rackBoundaryThree Q)
    (degenSubmoduleThree_le_comap_rackBoundaryThree Q)

/-- Definitional unfolding of `Quandle.quandleBoundaryThree`. -/
theorem quandleBoundaryThree_def :
    quandleBoundaryThree Q = (degenSubmoduleThree Q).mapQ (degenSubmoduleTwo Q)
      (Rack.rackBoundaryThree Q) (degenSubmoduleThree_le_comap_rackBoundaryThree Q) := by rfl

/-- Evaluation of `Quandle.quandleBoundaryThree Q` on a representative chain. -/
@[simp, grind =]
theorem quandleBoundaryThree_mk (c : Q × Q × Q →₀ ℤ) :
    quandleBoundaryThree Q (quandleChainThreeMk Q c) =
      quandleChainTwoMk Q (Rack.rackBoundaryThree Q c) := by rfl

/-- The quandle chain complex identity
$\partial_2^{\mathrm{Q}} \circ \partial_3^{\mathrm{Q}} = 0$. -/
theorem quandleBoundaryTwo_comp_quandleBoundaryThree :
    (quandleBoundaryTwo Q).comp (quandleBoundaryThree Q) = 0 := by
  apply Submodule.linearMap_qext; apply Finsupp.lhom_ext; intro ⟨x, y, z⟩ c
  simp only [LinearMap.comp_apply, ← quandleChainThreeMk_def, quandleBoundaryThree_mk,
    quandleBoundaryTwo_mk, Rack.rackBoundaryTwo_rackBoundaryThree, LinearMap.zero_apply]

/-- Pointwise form of `Quandle.quandleBoundaryTwo_comp_quandleBoundaryThree`. -/
@[simp]
theorem quandleBoundaryTwo_quandleBoundaryThree (c : quandleChainThree Q) :
    quandleBoundaryTwo Q (quandleBoundaryThree Q c) = 0 :=
  LinearMap.congr_fun (quandleBoundaryTwo_comp_quandleBoundaryThree Q) c

/-- The submodule $Z_2^{\mathrm{Q}}(Q) = \ker \partial_2^{\mathrm{Q}} \le C_2^{\mathrm{Q}}(Q)$
of quandle $2$-cycles. -/
noncomputable def quandleTwoCycles : Submodule ℤ (quandleChainTwo Q) :=
  LinearMap.ker (quandleBoundaryTwo Q)

/-- Definitional unfolding of `Quandle.quandleTwoCycles`. -/
theorem quandleTwoCycles_def : quandleTwoCycles Q = LinearMap.ker (quandleBoundaryTwo Q) := by rfl

variable {Q} in
/-- Membership characterization for `Quandle.quandleTwoCycles Q`. -/
@[simp, grind =]
theorem mem_quandleTwoCycles_iff {z : quandleChainTwo Q} :
    z ∈ quandleTwoCycles Q ↔ quandleBoundaryTwo Q z = 0 := by rfl

/-- The submodule $B_2^{\mathrm{Q}}(Q) \le Z_2^{\mathrm{Q}}(Q)$ of quandle $2$-boundaries,
viewed inside `Quandle.quandleTwoCycles Q`. -/
noncomputable def quandleTwoBoundaries : Submodule ℤ (quandleTwoCycles Q) :=
  (LinearMap.range (quandleBoundaryThree Q)).comap (quandleTwoCycles Q).subtype

/-- Definitional unfolding of `Quandle.quandleTwoBoundaries`. -/
theorem quandleTwoBoundaries_def :
    quandleTwoBoundaries Q =
      (LinearMap.range (quandleBoundaryThree Q)).comap (quandleTwoCycles Q).subtype := by rfl

variable {Q} in
/-- Membership characterization for `Quandle.quandleTwoBoundaries Q`. -/
@[simp, grind =]
theorem mem_quandleTwoBoundaries_iff {z : quandleTwoCycles Q} :
    z ∈ quandleTwoBoundaries Q ↔ z.val ∈ LinearMap.range (quandleBoundaryThree Q) := by rfl

/-- The **second quandle homology group**
$H_2^{\mathrm{Q}}(Q) = Z_2^{\mathrm{Q}}(Q) / B_2^{\mathrm{Q}}(Q)$ of a quandle $Q$ with
$\mathbb{Z}$-coefficients. -/
noncomputable abbrev SecondHomology : Type _ := quandleTwoCycles Q ⧸ quandleTwoBoundaries Q

/-- Canonical quotient map $Z_2^{\mathrm{Q}}(Q) \to_{\mathbb{Z}} H_2^{\mathrm{Q}}(Q)$. -/
noncomputable def secondHomologyMk : quandleTwoCycles Q →ₗ[ℤ] SecondHomology Q :=
  (quandleTwoBoundaries Q).mkQ

/-- Definitional unfolding of `Quandle.secondHomologyMk`. -/
theorem secondHomologyMk_def : secondHomologyMk Q = (quandleTwoBoundaries Q).mkQ := by rfl

namespace SecondHomology
variable {Q}

/-- `Quandle.secondHomologyMk Q` is surjective onto `Quandle.SecondHomology Q`. -/
theorem mk_surjective : Function.Surjective (secondHomologyMk Q) :=
  Submodule.mkQ_surjective (quandleTwoBoundaries Q)

/-- The homology class of a $2$-cycle `z` vanishes iff `z ∈ quandleTwoBoundaries Q`. -/
@[simp]
theorem mk_eq_zero_iff (z : quandleTwoCycles Q) :
    secondHomologyMk Q z = 0 ↔ z ∈ quandleTwoBoundaries Q :=
  Submodule.Quotient.mk_eq_zero (quandleTwoBoundaries Q)

/-- Two additive homomorphisms out of `Quandle.SecondHomology Q` are equal iff they agree on
every homology class `secondHomologyMk Q z`. -/
@[ext]
theorem addMonoidHom_ext {A : Type*} [AddCommGroup A] {f g : SecondHomology Q →+ A}
    (h : ∀ z : quandleTwoCycles Q, f (secondHomologyMk Q z) = g (secondHomologyMk Q z)) :
    f = g :=
  AddMonoidHom.ext fun x ↦ let ⟨z, hz⟩ := mk_surjective x; hz ▸ h z

/-- Two `ℤ`-linear maps out of `Quandle.SecondHomology Q` are equal iff they agree on every
homology class `secondHomologyMk Q z`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℤ M] {f g : SecondHomology Q →ₗ[ℤ] M}
    (h : ∀ z : quandleTwoCycles Q, f (secondHomologyMk Q z) = g (secondHomologyMk Q z)) :
    f = g :=
  LinearMap.ext fun x ↦ let ⟨z, hz⟩ := mk_surjective x; hz ▸ h z

end SecondHomology
end ChainComplex

section Functoriality

private noncomputable def chainOneMap {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) : (Q₁ →₀ ℤ) →ₗ[ℤ] (Q₂ →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ f

private noncomputable def chainTwoMap {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) : quandleChainTwo Q₁ →ₗ[ℤ] quandleChainTwo Q₂ :=
  (degenSubmoduleTwo Q₁).mapQ (degenSubmoduleTwo Q₂) (Finsupp.lmapDomain ℤ ℤ (Prod.map f f))
    (by rw [degenSubmoduleTwo, Submodule.span_le]; rintro _ ⟨x, rfl⟩
        simp [single_diag_mem_degenSubmoduleTwo (f x) 1])

private theorem chainTwoMap_mk {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) (c : Q₁ × Q₁ →₀ ℤ) :
    chainTwoMap f (quandleChainTwoMk Q₁ c) =
      quandleChainTwoMk Q₂ (Finsupp.lmapDomain ℤ ℤ (Prod.map f f) c) := rfl

private theorem chainOneMap_comp_quandleBoundaryTwo {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) :
    (chainOneMap f).comp (quandleBoundaryTwo Q₁) =
      (quandleBoundaryTwo Q₂).comp (chainTwoMap f) := by
  apply Submodule.linearMap_qext; ext ⟨x, y⟩
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ← quandleChainTwoMk_def,
    quandleBoundaryTwo_mk, Rack.rackBoundaryTwo_single, chainOneMap, chainTwoMap_mk,
    Finsupp.lmapDomain_apply, map_sub, Finsupp.mapDomain_single, Prod.map_apply, f.map_act]

private noncomputable def chainThreeMap {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) : quandleChainThree Q₁ →ₗ[ℤ] quandleChainThree Q₂ :=
  (degenSubmoduleThree Q₁).mapQ (degenSubmoduleThree Q₂)
    (Finsupp.lmapDomain ℤ ℤ (Prod.map f (Prod.map f f)))
    (by rw [degenSubmoduleThree, Submodule.span_le]; rintro _ ⟨x, y, z, hxy | hyz, rfl⟩
        · subst hxy; simp [single_mem_degenSubmoduleThree (Or.inl rfl) 1]
        · subst hyz; simp [single_mem_degenSubmoduleThree (Or.inr rfl) 1])

private theorem chainThreeMap_mk {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) (c : Q₁ × Q₁ × Q₁ →₀ ℤ) :
    chainThreeMap f (quandleChainThreeMk Q₁ c) =
      quandleChainThreeMk Q₂ (Finsupp.lmapDomain ℤ ℤ (Prod.map f (Prod.map f f)) c) := rfl

private theorem chainTwoMap_comp_quandleBoundaryThree {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) :
    (chainTwoMap f).comp (quandleBoundaryThree Q₁) =
      (quandleBoundaryThree Q₂).comp (chainThreeMap f) := by
  apply Submodule.linearMap_qext; apply Finsupp.lhom_ext; intro ⟨x, y, z⟩ c
  simp only [LinearMap.comp_apply, ← quandleChainThreeMk_def, quandleBoundaryThree_mk,
    chainThreeMap_mk, Rack.rackBoundaryThree_single, map_sub, map_add, chainTwoMap_mk,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Prod.map_apply, f.map_act]

private noncomputable def cyclesMap {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (f : Q₁ →◃ Q₂) : quandleTwoCycles Q₁ →ₗ[ℤ] quandleTwoCycles Q₂ where
  toFun z := ⟨chainTwoMap f z.val, by
    have hcomp := LinearMap.congr_fun (chainOneMap_comp_quandleBoundaryTwo f) z.val
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_quandleTwoCycles_iff.mp z.property,
      map_zero] at hcomp; exact hcomp.symm⟩
  map_add' z₁ z₂ := Subtype.ext (map_add _ z₁.val z₂.val)
  map_smul' c z := Subtype.ext (LinearMap.map_smul _ c z.val)

private theorem cyclesMap_le_comap {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (f : Q₁ →◃ Q₂) :
    quandleTwoBoundaries Q₁ ≤ Submodule.comap (cyclesMap f) (quandleTwoBoundaries Q₂) := by
  rintro z hz; obtain ⟨w, hw⟩ := mem_quandleTwoBoundaries_iff.mp hz
  refine mem_quandleTwoBoundaries_iff.mpr ⟨chainThreeMap f w, ?_⟩
  change quandleBoundaryThree Q₂ (chainThreeMap f w) = chainTwoMap f z.val
  have hcomp := LinearMap.congr_fun (chainTwoMap_comp_quandleBoundaryThree f) w
  simpa only [LinearMap.comp_apply, hw] using hcomp.symm

namespace SecondHomology

/-- Induced additive homomorphism $H_2^{\mathrm{Q}}(Q_1) \to+ H_2^{\mathrm{Q}}(Q_2)$ associated
to a quandle homomorphism `f : Q₁ →◃ Q₂`. -/
noncomputable def map {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (f : Q₁ →◃ Q₂) :
    SecondHomology Q₁ →+ SecondHomology Q₂ :=
  ((quandleTwoBoundaries Q₁).mapQ (quandleTwoBoundaries Q₂) (cyclesMap f)
    (cyclesMap_le_comap f)).toAddMonoidHom

/-- Action of `Quandle.SecondHomology.map f` on a homology class `secondHomologyMk Q₁ z`. -/
theorem map_mk {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (f : Q₁ →◃ Q₂)
    (c : Q₁ × Q₁ →₀ ℤ) (hc : quandleChainTwoMk Q₁ c ∈ quandleTwoCycles Q₁)
    (hc' : quandleChainTwoMk Q₂ (Finsupp.lmapDomain ℤ ℤ (Prod.map f f) c) ∈
      quandleTwoCycles Q₂) :
    map f (secondHomologyMk Q₁ ⟨quandleChainTwoMk Q₁ c, hc⟩) =
      secondHomologyMk Q₂
        ⟨quandleChainTwoMk Q₂ (Finsupp.lmapDomain ℤ ℤ (Prod.map f f) c), hc'⟩ := by rfl

/-- `Quandle.SecondHomology.map` sends the identity homomorphism to `AddMonoidHom.id`. -/
@[simp]
theorem map_id (Q : Type*) [Quandle Q] :
    map (ShelfHom.id Q) = AddMonoidHom.id (SecondHomology Q) := by
  ext ⟨c, hc⟩; obtain ⟨w, rfl⟩ := quandleChainTwoMk_surjective Q c
  have hid : Prod.map (⇑(ShelfHom.id Q)) (⇑(ShelfHom.id Q)) = _root_.id := by ext ⟨x, y⟩ <;> rfl
  have hc' : quandleChainTwoMk Q
      (Finsupp.lmapDomain ℤ ℤ (Prod.map (⇑(ShelfHom.id Q)) (⇑(ShelfHom.id Q))) w) ∈
      quandleTwoCycles Q := by simpa [hid] using hc
  rw [map_mk (ShelfHom.id Q) w hc hc']
  simp only [hid, Finsupp.lmapDomain_id, LinearMap.id_apply, AddMonoidHom.id_apply]

/-- Functoriality of `Quandle.SecondHomology.map` under composition of shelf homomorphisms. -/
theorem map_comp {Q₁ Q₂ Q₃ : Type*} [Quandle Q₁] [Quandle Q₂] [Quandle Q₃]
    (g : Q₂ →◃ Q₃) (f : Q₁ →◃ Q₂) : map (g.comp f) = (map g).comp (map f) := by
  ext ⟨c, hc⟩; obtain ⟨w, rfl⟩ := quandleChainTwoMk_surjective Q₁ c
  have hcomp : Prod.map (⇑(g.comp f)) (⇑(g.comp f)) =
      Prod.map (⇑g) (⇑g) ∘ Prod.map (⇑f) (⇑f) := by ext ⟨x, y⟩ <;> rfl
  have hc₁ : quandleChainTwoMk Q₂ (Finsupp.lmapDomain ℤ ℤ (Prod.map f f) w) ∈
      quandleTwoCycles Q₂ := (cyclesMap f ⟨quandleChainTwoMk Q₁ w, hc⟩).property
  have hc₂ : quandleChainTwoMk Q₃
      (Finsupp.lmapDomain ℤ ℤ (Prod.map g g) (Finsupp.lmapDomain ℤ ℤ (Prod.map f f) w)) ∈
      quandleTwoCycles Q₃ := (cyclesMap g ⟨_, hc₁⟩).property
  have hc₃ : quandleChainTwoMk Q₃
      (Finsupp.lmapDomain ℤ ℤ (Prod.map (g.comp f) (g.comp f)) w) ∈ quandleTwoCycles Q₃ := by
    simpa [hcomp, Finsupp.lmapDomain_comp] using hc₂
  rw [map_mk (g.comp f) w hc hc₃, AddMonoidHom.comp_apply, map_mk f w hc hc₁, map_mk g _ hc₁ hc₂]
  simp only [hcomp, Finsupp.lmapDomain_comp, LinearMap.comp_apply]

/-- Pointwise composition law for `Quandle.SecondHomology.map`. -/
@[simp]
theorem map_comp_apply {Q₁ Q₂ Q₃ : Type*} [Quandle Q₁] [Quandle Q₂] [Quandle Q₃]
    (g : Q₂ →◃ Q₃) (f : Q₁ →◃ Q₂) (x : SecondHomology Q₁) :
    map g (map f x) = map (g.comp f) x :=
  (DFunLike.congr_fun (map_comp g f) x).symm

/-- Induced additive group isomorphism $H_2^{\mathrm{Q}}(Q_1) \simeq+ H_2^{\mathrm{Q}}(Q_2)$
associated to a quandle equivalence `e : Q₁ ≃◃ Q₂`. -/
noncomputable def mapEquiv {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    SecondHomology Q₁ ≃+ SecondHomology Q₂ :=
  { map e.toShelfHom with
    invFun := map e.symm.toShelfHom
    left_inv := fun x ↦ by
      change map e.symm.toShelfHom (map e.toShelfHom x) = x
      rw [map_comp_apply, show e.symm.toShelfHom.comp e.toShelfHom = ShelfHom.id Q₁ from by
        ext y; exact e.symm_apply_apply y, map_id, AddMonoidHom.id_apply]
    right_inv := fun x ↦ by
      change map e.toShelfHom (map e.symm.toShelfHom x) = x
      rw [map_comp_apply, show e.toShelfHom.comp e.symm.toShelfHom = ShelfHom.id Q₂ from by
        ext y; exact e.apply_symm_apply y, map_id, AddMonoidHom.id_apply] }

/-- Underlying `AddMonoidHom` of `Quandle.SecondHomology.mapEquiv e`. -/
@[simp]
theorem toAddMonoidHom_mapEquiv {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    (mapEquiv e : SecondHomology Q₁ →+ SecondHomology Q₂) = map e.toShelfHom := by rfl

/-- Evaluation of `Quandle.SecondHomology.mapEquiv e` on `x`. -/
@[simp, grind =]
theorem mapEquiv_apply {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂)
    (x : SecondHomology Q₁) : mapEquiv e x = map e.toShelfHom x := by rfl

/-- Evaluation of `(Quandle.SecondHomology.mapEquiv e).symm` on `y`. -/
@[simp, grind =]
theorem mapEquiv_symm_apply {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂)
    (y : SecondHomology Q₂) : (mapEquiv e).symm y = map e.symm.toShelfHom y := by rfl

/-- `Quandle.SecondHomology.mapEquiv` preserves `ShelfEquiv.refl Q`. -/
@[simp]
theorem mapEquiv_refl (Q : Type*) [Quandle Q] :
    mapEquiv (ShelfEquiv.refl Q) = AddEquiv.refl (SecondHomology Q) := by
  ext x; simp [ShelfEquiv.toShelfHom_refl]

/-- Compatibility of `Quandle.SecondHomology.mapEquiv` with `ShelfEquiv.trans`. -/
theorem mapEquiv_trans {Q₁ Q₂ Q₃ : Type*} [Quandle Q₁] [Quandle Q₂] [Quandle Q₃]
    (e₁ : Q₁ ≃◃ Q₂) (e₂ : Q₂ ≃◃ Q₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by ext x; simp

end SecondHomology
end Functoriality

/-! ### Kronecker Pairing with `QuandleH2` -/

section Pairing

private noncomputable def evalCocycleChain {Q A : Type*} [Quandle Q] [AddCommGroup A]
    (φ : Shelf.quandleTwoCocycleSubgroup Q A) : quandleChainTwo Q →ₗ[ℤ] A :=
  (degenSubmoduleTwo Q).liftQ (Finsupp.lift A ℤ (Q × Q) φ.val)
    (by rw [degenSubmoduleTwo, Submodule.span_le]; rintro _ ⟨x, rfl⟩; simp [φ.property.2 x])

private theorem evalCocycle_rackBoundaryThree {Q A : Type*} [Quandle Q] [AddCommGroup A]
    (φ : Shelf.quandleTwoCocycleSubgroup Q A) (c : Q × Q × Q →₀ ℤ) :
    Finsupp.lift A ℤ (Q × Q) φ.val (Rack.rackBoundaryThree Q c) = 0 := by
  refine LinearMap.congr_fun (show (Finsupp.lift A ℤ (Q × Q) φ.val).comp
      (Rack.rackBoundaryThree Q) = 0 by
    apply Finsupp.lhom_ext'; rintro ⟨x, y, z⟩; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Rack.rackBoundaryThree_single,
      map_sub, map_add, lift_single, one_smul, LinearMap.zero_apply]
    rw [sub_sub, sub_eq_zero]; exact φ.property.1 x y z) c

private noncomputable def evalCocycleHomology {Q A : Type*} [Quandle Q] [AddCommGroup A]
    (φ : Shelf.quandleTwoCocycleSubgroup Q A) : SecondHomology Q →+ A :=
  ((quandleTwoBoundaries Q).liftQ ((evalCocycleChain φ).comp (quandleTwoCycles Q).subtype)
    (fun z hz ↦ by
      obtain ⟨w, hw⟩ := mem_quandleTwoBoundaries_iff.mp hz
      obtain ⟨c, rfl⟩ := quandleChainThreeMk_surjective Q w
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← hw,
        quandleBoundaryThree_mk]
      exact evalCocycle_rackBoundaryThree φ c)).toAddMonoidHom

private theorem lift_twoCoboundary {Q A : Type*} [Quandle Q] [AddCommGroup A]
    (γ : Q → A) (w : Q × Q →₀ ℤ) :
    (Finsupp.lift A ℤ (Q × Q) (Shelf.twoCoboundary γ)) w =
      (Finsupp.lift A ℤ Q γ) (Rack.rackBoundaryTwo Q w) := by
  refine LinearMap.congr_fun (show Finsupp.lift A ℤ (Q × Q) (Shelf.twoCoboundary γ) =
      (Finsupp.lift A ℤ Q γ).comp (Rack.rackBoundaryTwo Q) by
    apply Finsupp.lhom_ext'; rintro ⟨x, y⟩; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Rack.rackBoundaryTwo_single,
      map_sub, lift_single, one_smul, Shelf.twoCoboundary_apply]) w

private noncomputable def evalCocycleAddHom (Q A : Type*) [Quandle Q] [AddCommGroup A] :
    Shelf.quandleTwoCocycleSubgroup Q A →+ (SecondHomology Q →+ A) where
  toFun := evalCocycleHomology
  map_zero' := by
    ext ⟨c, _⟩; obtain ⟨w, rfl⟩ := quandleChainTwoMk_surjective Q c
    change (Finsupp.lift A ℤ (Q × Q) (0 : Q × Q → A)) w = 0; simp
  map_add' φ₁ φ₂ := by
    ext ⟨c, _⟩; obtain ⟨w, rfl⟩ := quandleChainTwoMk_surjective Q c
    change (Finsupp.lift A ℤ (Q × Q) (φ₁.val + φ₂.val)) w =
      (Finsupp.lift A ℤ (Q × Q) φ₁.val) w + (Finsupp.lift A ℤ (Q × Q) φ₂.val) w
    rw [map_add, LinearMap.add_apply]

variable (Q A : Type*) [Quandle Q] [AddCommGroup A]

/-- The canonical Kronecker pairing
$H^2_{\mathrm{Q}}(Q, A) \to+ (H_2^{\mathrm{Q}}(Q) \to+ A)$ evaluating quandle $2$-cohomology
classes on quandle $2$-homology classes. -/
noncomputable def secondHomologyPairing : QuandleH2 Q A →+ (SecondHomology Q →+ A) :=
  QuotientAddGroup.lift (quandleCoboundarySubgroup Q A) (evalCocycleAddHom Q A)
    (fun φ hφ ↦ by
      obtain ⟨γ, hγ⟩ := hφ
      have hfun : Shelf.twoCoboundary γ = φ.val := congrArg (fun g ↦ (g : Q × Q → A)) hγ
      ext ⟨c, hc⟩; obtain ⟨w, rfl⟩ := quandleChainTwoMk_surjective Q c
      have hbound : Rack.rackBoundaryTwo Q w = 0 := by
        simpa only [mem_quandleTwoCycles_iff, quandleBoundaryTwo_mk] using hc
      change (Finsupp.lift A ℤ (Q × Q) φ.val) w = 0
      rw [← hfun, lift_twoCoboundary, hbound, map_zero])

variable {Q A} in
/-- Evaluation of `Quandle.secondHomologyPairing` on `quandleH2Class Q A φ` and a cycle
represented by `c : Q × Q →₀ ℤ`. -/
@[simp, grind =]
theorem secondHomologyPairing_class_mk (φ : Shelf.quandleTwoCocycleSubgroup Q A)
    (c : Q × Q →₀ ℤ) (hc : quandleChainTwoMk Q c ∈ quandleTwoCycles Q) :
    secondHomologyPairing Q A (quandleH2Class Q A φ)
        (secondHomologyMk Q ⟨quandleChainTwoMk Q c, hc⟩) =
      c.sum fun p k ↦ k • φ.val p := by rfl

end Pairing
end Quandle

/-! ### Eisermann's Formula -/

namespace Rack
section Stabilizer
variable (R : Type*) [Rack R]

/-- The stabilizer in `Rack.EnvelGroup R` of `a : R` under `Rack.envelAction`. -/
def envelStabilizer (a : R) : Subgroup (EnvelGroup R) :=
  (MulAction.stabilizer (Equiv.Perm R) a).comap Rack.envelAction

/-- Definitional unfolding of `Rack.envelStabilizer`. -/
theorem envelStabilizer_def (a : R) :
    envelStabilizer R a = (MulAction.stabilizer (Equiv.Perm R) a).comap Rack.envelAction := by rfl

variable {R} in
/-- An element `w : EnvelGroup R` lies in `Rack.envelStabilizer R a` iff
`Rack.envelAction w a = a`. -/
@[simp, grind =]
theorem mem_envelStabilizer_iff {a : R} {w : EnvelGroup R} :
    w ∈ envelStabilizer R a ↔ envelAction w a = a := Iff.rfl

variable {R} in
/-- Every element of `Rack.envelStabilizer R a` commutes with `Rack.toEnvelGroup R a`. -/
theorem commute_toEnvelGroup_of_mem_envelStabilizer {a : R} {w : EnvelGroup R}
    (hw : w ∈ envelStabilizer R a) : Commute w (toEnvelGroup R a) := by
  have hconj := conj_toEnvelGroup w a
  rw [envelAutAction_apply_eq_envelAction, (mem_envelStabilizer_iff).mp hw] at hconj
  exact (eq_mul_inv_iff_mul_eq.mp hconj.symm).symm

end Stabilizer
end Rack

namespace Quandle
section Eisermann

/-- On a quandle `Q`, every `Rack.toEnvelGroup Q a` stabilizes `a` under `Rack.envelAction`. -/
theorem toEnvelGroup_mem_envelStabilizer {Q : Type*} [Quandle Q] (a : Q) :
    Rack.toEnvelGroup Q a ∈ Rack.envelStabilizer Q a := by
  rw [Rack.mem_envelStabilizer_iff, Rack.envelAction_prop, fix]

private theorem envelAction_inv_eq {Q : Type*} [Quandle Q] {g : Rack.EnvelGroup Q} {a b : Q}
    (h : Rack.envelAction g a = b) : Rack.envelAction g⁻¹ b = a := by
  rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.coe_one, id_eq]

private theorem envelAction_mul_inv {Q : Type*} [Quandle Q] (g : Rack.EnvelGroup Q) (a : Q) :
    Rack.envelAction g (Rack.envelAction g⁻¹ a) = a := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq]

private noncomputable abbrev c2ModB2 (Q : Type*) [Quandle Q] : Type _ :=
  quandleChainTwo Q ⧸ LinearMap.range (quandleBoundaryThree Q)

private noncomputable def qC (Q : Type*) [Quandle Q] : quandleChainTwo Q →ₗ[ℤ] c2ModB2 Q :=
  (LinearMap.range (quandleBoundaryThree Q)).mkQ

private noncomputable def cl (Q : Type*) [Quandle Q] (p : Q × Q) : c2ModB2 Q :=
  qC Q (quandleChainTwoMk Q (Finsupp.single p 1))

private theorem cl_diag {Q : Type*} [Quandle Q] (x : Q) : cl Q (x, x) = 0 := by simp [cl]

private theorem cl_cocycle {Q : Type*} [Quandle Q] (x y z : Q) :
    cl Q (x, y ◃ z) + cl Q (y, z) = cl Q (x ◃ y, x ◃ z) + cl Q (x, z) := by
  have h0 : qC Q (quandleBoundaryThree Q (quandleChainThreeMk Q (Finsupp.single (x, y, z) 1))) =
      0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
  simp only [quandleBoundaryThree_mk, Rack.rackBoundaryThree_single, map_sub, map_add] at h0
  change cl Q (x, y ◃ z) + cl Q (y, z) - cl Q (x ◃ y, x ◃ z) - cl Q (x, z) = 0 at h0
  rw [sub_sub, sub_eq_zero] at h0; exact h0

private noncomputable def d2C (Q : Type*) [Quandle Q] : c2ModB2 Q →ₗ[ℤ] (Q →₀ ℤ) :=
  (LinearMap.range (quandleBoundaryThree Q)).liftQ (quandleBoundaryTwo Q)
    (by rintro _ ⟨w, rfl⟩; simp)

private theorem d2C_qC {Q : Type*} [Quandle Q] (c : quandleChainTwo Q) :
    d2C Q (qC Q c) = quandleBoundaryTwo Q c := rfl

private noncomputable def secondHomologyEquivKerD2C (Q : Type*) [Quandle Q] :
    SecondHomology Q ≃+ LinearMap.ker (d2C Q) :=
  let qMap : quandleTwoCycles Q →ₗ[ℤ] LinearMap.ker (d2C Q) :=
    { toFun := fun z ↦ ⟨qC Q z.val, by rw [LinearMap.mem_ker, d2C_qC]; exact z.property⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add (qC Q) z₁.val z₂.val)
      map_smul' := fun r z ↦ Subtype.ext (map_smul (qC Q) r z.val) }
  let fwd : SecondHomology Q →+ LinearMap.ker (d2C Q) :=
    ((quandleTwoBoundaries Q).liftQ qMap (fun z hz ↦ by
      obtain ⟨w, hw⟩ := mem_quandleTwoBoundaries_iff.mp hz
      apply Subtype.ext; change qC Q z.val = 0; rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩)).toAddMonoidHom
  { fwd with
    invFun := fun c ↦ by
      classical
      have hsurj : ∃ w : quandleChainTwo Q, qC Q w = c.val := Submodule.mkQ_surjective _ c.val
      have hw : Classical.choose hsurj ∈ quandleTwoCycles Q := by
        rw [mem_quandleTwoCycles_iff, ← d2C_qC, Classical.choose_spec hsurj]; exact c.property
      exact secondHomologyMk Q ⟨Classical.choose hsurj, hw⟩
    left_inv := fun x ↦ by
      obtain ⟨z, rfl⟩ := SecondHomology.mk_surjective x
      change secondHomologyMk Q ⟨_, _⟩ = secondHomologyMk Q z
      rw [← sub_eq_zero, ← map_sub, SecondHomology.mk_eq_zero_iff, mem_quandleTwoBoundaries_iff]
      have hspec := Classical.choose_spec (Submodule.mkQ_surjective
        (LinearMap.range (quandleBoundaryThree Q)) (fwd (secondHomologyMk Q z)).val)
      change qC Q _ = qC Q z.val at hspec; rw [← sub_eq_zero, ← map_sub] at hspec
      exact (Submodule.Quotient.mk_eq_zero _).mp hspec
    right_inv := fun c ↦ Subtype.ext (by
      change qC Q _ = c.val
      exact Classical.choose_spec (Submodule.mkQ_surjective
        (LinearMap.range (quandleBoundaryThree Q)) c.val)) }

private theorem secondHomologyEquivKerD2C_mk {Q : Type*} [Quandle Q] (z : quandleTwoCycles Q) :
    (secondHomologyEquivKerD2C Q (secondHomologyMk Q z)).val = qC Q z.val := by rfl

private theorem secondHomologyEquivKerD2C_symm_val {Q : Type*} [Quandle Q]
    (c : LinearMap.ker (d2C Q)) :
    (secondHomologyEquivKerD2C Q (secondHomologyEquivKerD2C Q |>.symm c)).val = c.val := by simp

private noncomputable def actPerm (Q : Type*) [Quandle Q] :
    Equiv.Perm Q →* MulAut (Multiplicative (Q → c2ModB2 Q)) where
  toFun σ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (fun u ↦ g.toAdd (σ⁻¹ u))
      invFun := fun g ↦ Multiplicative.ofAdd (fun u ↦ g.toAdd (σ u))
      left_inv := fun g ↦ Multiplicative.toAdd.injective (funext fun u ↦ by simp)
      right_inv := fun g ↦ Multiplicative.toAdd.injective (funext fun u ↦ by simp)
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' σ₁ σ₂ := MulEquiv.ext fun g ↦ Multiplicative.toAdd.injective (funext fun u ↦ by
    change g.toAdd ((σ₁ * σ₂)⁻¹ u) = g.toAdd (σ₂⁻¹ (σ₁⁻¹ u)); simp [Equiv.Perm.mul_apply])

private theorem actPerm_apply {Q : Type*} [Quandle Q] (σ : Equiv.Perm Q)
    (g : Multiplicative (Q → c2ModB2 Q)) (u : Q) : (actPerm Q σ g).toAdd u = g.toAdd (σ⁻¹ u) := rfl

private noncomputable def cHom (Q : Type*) [Quandle Q] :
    Rack.EnvelGroup Q →* Multiplicative (Q → c2ModB2 Q) ⋊[actPerm Q] Equiv.Perm Q :=
  Rack.toEnvelGroup.map
    { toFun := fun y ↦ ⟨Multiplicative.ofAdd (fun u ↦ cl Q (y, y ◃⁻¹ u)), Rack.act' y⟩
      map_act' := fun {y z} ↦ by
        change _ = (⟨Multiplicative.ofAdd _, Rack.act' y⟩ : _ ⋊[actPerm Q] _) *
          ⟨Multiplicative.ofAdd _, Rack.act' z⟩ *
          (⟨Multiplicative.ofAdd _, Rack.act' y⟩ : _ ⋊[actPerm Q] _)⁻¹
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective; ext u
          simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
            SemidirectProduct.mul_right, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply,
            actPerm_apply, inv_inv, toAdd_ofAdd]
          change cl Q (y ◃ z, (y ◃ z) ◃⁻¹ u) =
            cl Q (y, y ◃⁻¹ u) + cl Q (z, z ◃⁻¹ ((Rack.act' y)⁻¹ u)) +
              (-cl Q (y, y ◃⁻¹ ((Rack.act' y) ((Rack.act' y * Rack.act' z)⁻¹ u))))
          have hinv : (Rack.act' y) ((Rack.act' y * Rack.act' z)⁻¹ u) = (y ◃ z) ◃⁻¹ u := by
            have hact : (Rack.act' (y ◃ z))⁻¹ u =
                ((Rack.act' y * Rack.act' z) * (Rack.act' y)⁻¹)⁻¹ u := by rw [Rack.ad_conj y z]
            simpa only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Rack.invAct_apply] using
              hact.symm
          rw [hinv]
          let w := z ◃⁻¹ (y ◃⁻¹ u)
          have hu1 : y ◃⁻¹ u = z ◃ w := (Rack.act_invAct_eq z (y ◃⁻¹ u)).symm
          have hu2 : (y ◃ z) ◃⁻¹ u = y ◃ w := by
            rw [← Rack.left_cancel (y ◃ z), Rack.act_invAct_eq, ← Shelf.self_distrib, ← hu1,
              Rack.act_invAct_eq]
          simp only [Rack.invAct_apply, hu1, hu2, Rack.invAct_act_eq]
          rw [← add_neg_cancel_right (cl Q (y ◃ z, y ◃ w)) (cl Q (y, w)), ← cl_cocycle y z w]
        · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
            Rack.ad_conj y z] }

private theorem cHom_right {Q : Type*} [Quandle Q] (g : Rack.EnvelGroup Q) :
    (cHom Q g).right = Rack.envelAction g := by
  have hhom : SemidirectProduct.rightHom.comp (cHom Q) = Rack.envelAction := by
    apply Rack.EnvelGroup.hom_ext; intro y
    change (cHom Q (Rack.toEnvelGroup Q y)).right = Rack.act' y
    rw [cHom, Rack.toEnvelGroup.map_toEnvelGroup]; rfl
  exact DFunLike.congr_fun hhom g

private theorem cHom_mul_left {Q : Type*} [Quandle Q] (g₁ g₂ : Rack.EnvelGroup Q) (a : Q) :
    (cHom Q (g₁ * g₂)).left.toAdd a =
      (cHom Q g₁).left.toAdd a + (cHom Q g₂).left.toAdd (Rack.envelAction g₁⁻¹ a) := by
  rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, Pi.add_apply, actPerm_apply, cHom_right,
    map_inv]

private theorem cHom_inv_left {Q : Type*} [Quandle Q] (g : Rack.EnvelGroup Q) (a : Q) :
    (cHom Q g⁻¹).left.toAdd a = -(cHom Q g).left.toAdd (Rack.envelAction g a) := by
  rw [map_inv, SemidirectProduct.inv_left, actPerm_apply, toAdd_inv, Pi.neg_apply, cHom_right,
    inv_inv]

private theorem cHom_toEnvelGroup_left {Q : Type*} [Quandle Q] (y a : Q) :
    (cHom Q (Rack.toEnvelGroup Q y)).left.toAdd a = cl Q (y, y ◃⁻¹ a) := by
  rw [cHom, Rack.toEnvelGroup.map_toEnvelGroup]; rfl

private theorem d2C_cHom_left {Q : Type*} [Quandle Q] (g : Rack.EnvelGroup Q) (a : Q) :
    d2C Q ((cHom Q g).left.toAdd a) =
      Finsupp.single a 1 - Finsupp.single (Rack.envelAction g⁻¹ a) 1 := by
  have hg : g ∈ Subgroup.closure (Set.range (Rack.toEnvelGroup Q)) := by
    rw [Rack.EnvelGroup.closure_range_toEnvelGroup]; trivial
  revert a
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨y, rfl⟩ := hu; intro a; rw [cHom_toEnvelGroup_left]
    change quandleBoundaryTwo Q (quandleChainTwoMk Q (Finsupp.single (y, y ◃⁻¹ a) 1)) = _
    have hy : Rack.envelAction (Rack.toEnvelGroup Q y) (y ◃⁻¹ a) = a := by
      rw [Rack.envelAction_prop, Rack.act_invAct_eq]
    rw [quandleBoundaryTwo_mk, Rack.rackBoundaryTwo_single, Rack.act_invAct_eq,
      envelAction_inv_eq hy]
  | one => intro a; simp
  | mul u v _ _ ihu ihv =>
    intro a; rw [cHom_mul_left, map_add, ihu a, ihv (Rack.envelAction u⁻¹ a), mul_inv_rev,
      map_mul, Equiv.Perm.mul_apply]; abel
  | inv u _ ihu =>
    intro a; rw [cHom_inv_left, map_neg, ihu (Rack.envelAction u a), inv_inv,
      envelAction_inv_eq (g := u) rfl]; abel

section
variable {Q : Type*} [Quandle Q]

private theorem orb_act {x y : Q} :
    (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) (y ◃ x)) =
      Quotient.mk _ x :=
  Quotient.sound ⟨⟨Rack.innerAut y, Rack.innerAut_mem_innerAutSubgroup y⟩, rfl⟩

private theorem orb_envelAction (g : Rack.EnvelGroup Q) (x : Q) :
    (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) (Rack.envelAction g x)) =
      Quotient.mk _ x := by
  have hmem : Rack.envelAutAction Q g ∈ Rack.innerAutSubgroup Q := by
    rw [← Rack.range_envelAutAction]; exact ⟨g, rfl⟩
  exact Quotient.sound ⟨⟨Rack.envelAutAction Q g, hmem⟩,
    Rack.envelAutAction_apply_eq_envelAction g x⟩

private abbrev Orbit (Q : Type*) [Rack Q] :=
  MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q

private abbrev StabKer (Q : Type*) [Rack Q] (a : Q) : Subgroup (Rack.EnvelGroup Q) :=
  Rack.envelStabilizer Q a ⊓ (Rack.envelAugmentation Q).ker

private abbrev EisSum (Q : Type*) [Rack Q] (rep : Orbit Q → Q) :=
  ⨁ 𝒪, Additive (Group.Abelianization (StabKer Q (rep 𝒪)))

private theorem exists_repSection (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (x : Q) :
    ∃ r ∈ (Rack.envelAugmentation Q).ker, Rack.envelAction r (rep (Quotient.mk _ x)) = x := by
  obtain ⟨g, hg⟩ := Quotient.exact (hrep (Quotient.mk _ x))
  have hmem : (g⁻¹ : Rack.innerAutSubgroup Q).val ∈ (Rack.envelAutAction Q).range := by
    rw [Rack.range_envelAutAction]; exact g⁻¹.property
  obtain ⟨w, hw⟩ := hmem
  have hwact : Rack.envelAction w (rep (Quotient.mk _ x)) = x := by
    rw [← Rack.envelAutAction_apply_eq_envelAction, hw]
    change g⁻¹ • rep (Quotient.mk _ x) = x; rw [← hg, inv_smul_smul]
  let a₀ := rep (Quotient.mk _ x); let k := (Rack.envelAugmentation Q w).toAdd
  refine ⟨w * Rack.toEnvelGroup Q a₀ ^ (-k), ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul]; apply Multiplicative.toAdd.injective
    rw [toAdd_mul, Rack.envelAugmentation_toEnvelGroup_zpow, toAdd_one]; omega
  · have hfix := (Rack.mem_envelStabilizer_iff).mp
      (Subgroup.zpow_mem (Rack.envelStabilizer Q a₀) (toEnvelGroup_mem_envelStabilizer a₀) (-k))
    rw [map_mul, Equiv.Perm.mul_apply, hfix, hwact]

private noncomputable def repSection (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (x : Q) : Rack.EnvelGroup Q := by
  classical
  exact if x = rep (Quotient.mk _ x) then 1 else Classical.choose (exists_repSection rep hrep x)

private theorem repSection_mem_ker (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (x : Q) : repSection rep hrep x ∈ (Rack.envelAugmentation Q).ker := by
  classical
  dsimp only [repSection]; split_ifs
  · exact Subgroup.one_mem _
  · exact (Classical.choose_spec (exists_repSection rep hrep x)).1

private theorem envelAction_repSection (rep : Orbit Q → Q)
    (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪) (x : Q) :
    Rack.envelAction (repSection rep hrep x) (rep (Quotient.mk _ x)) = x := by
  classical
  dsimp only [repSection]; split_ifs with hx
  · rw [map_one, Equiv.Perm.coe_one, id_eq, ← hx]
  · exact (Classical.choose_spec (exists_repSection rep hrep x)).2

private theorem repSection_rep (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (𝒪 : Orbit Q) : repSection rep hrep (rep 𝒪) = 1 := by
  classical
  dsimp only [repSection]; split_ifs with hne
  · rfl
  · exact absurd (congrArg rep (hrep 𝒪).symm) hne

private noncomputable def sPair (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (y x : Q) : Rack.EnvelGroup Q :=
  (repSection rep hrep (y ◃ x))⁻¹ * Rack.toEnvelGroup Q y * repSection rep hrep x

private noncomputable def fPair (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (y x : Q) : Rack.EnvelGroup Q :=
  (Rack.toEnvelGroup Q (rep (Quotient.mk _ x)))⁻¹ * sPair rep hrep y x

private theorem sPair_mem_envelStabilizer (rep : Orbit Q → Q)
    (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪) (y x : Q) :
    sPair rep hrep y x ∈ Rack.envelStabilizer Q (rep (Quotient.mk _ x)) := by
  rw [Rack.mem_envelStabilizer_iff, sPair, map_mul, map_mul, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, envelAction_repSection, Rack.envelAction_prop]
  have hyx := envelAction_repSection rep hrep (y ◃ x); rw [orb_act] at hyx
  exact envelAction_inv_eq hyx

private theorem fPair_mem (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (y x : Q) : fPair rep hrep y x ∈ StabKer Q (rep (Quotient.mk _ x)) := by
  rw [Subgroup.mem_inf, MonoidHom.mem_ker]
  refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (toEnvelGroup_mem_envelStabilizer _))
    (sPair_mem_envelStabilizer rep hrep y x), ?_⟩
  rw [fPair, sPair]
  have h1 := MonoidHom.mem_ker.mp (repSection_mem_ker rep hrep x)
  have h2 := MonoidHom.mem_ker.mp (repSection_mem_ker rep hrep (y ◃ x))
  simp only [map_mul, map_inv, h1, h2, Rack.envelAugmentation_toEnvelGroup, inv_one, one_mul,
    mul_one, inv_mul_cancel]

private theorem fPair_diag (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (x : Q) : fPair rep hrep x x = 1 := by
  rw [fPair, sPair, fix]
  have hconj := Rack.conj_toEnvelGroup (repSection rep hrep x)⁻¹ x
  rw [inv_inv, Rack.envelAutAction_apply_eq_envelAction,
    envelAction_inv_eq (envelAction_repSection rep hrep x)] at hconj
  rw [hconj, inv_mul_cancel]

private theorem sPair_mul_sPair (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (u v x : Q) :
    sPair rep hrep u (v ◃ x) * sPair rep hrep v x =
      sPair rep hrep (u ◃ v) (u ◃ x) * sPair rep hrep u x := by
  simp only [sPair, Rack.toEnvelGroup_act]
  rw [Shelf.self_distrib (x := u) (y := v) (z := x)]; group

private theorem fPair_boundaryThree (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (u v x : Q) :
    fPair rep hrep u (v ◃ x) * fPair rep hrep v x =
      fPair rep hrep (u ◃ v) (u ◃ x) * fPair rep hrep u x := by
  let a₀ := rep (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x)
  have h1 : rep (Quotient.mk _ (v ◃ x)) = a₀ := congrArg rep orb_act
  have h2 : rep (Quotient.mk _ (u ◃ x)) = a₀ := congrArg rep orb_act
  have hc1 : Commute (Rack.toEnvelGroup Q a₀)⁻¹ (sPair rep hrep u (v ◃ x)) :=
    (Rack.commute_toEnvelGroup_of_mem_envelStabilizer (by
      simpa only [h1] using sPair_mem_envelStabilizer rep hrep u (v ◃ x))).symm.inv_left
  have hc2 : Commute (Rack.toEnvelGroup Q a₀)⁻¹ (sPair rep hrep (u ◃ v) (u ◃ x)) :=
    (Rack.commute_toEnvelGroup_of_mem_envelStabilizer (by
      simpa only [h2] using sPair_mem_envelStabilizer rep hrep (u ◃ v) (u ◃ x))).symm.inv_left
  simp only [fPair, h1, h2]
  let g := (Rack.toEnvelGroup Q a₀)⁻¹
  let s₁ := sPair rep hrep u (v ◃ x); let s₂ := sPair rep hrep v x
  let t₁ := sPair rep hrep (u ◃ v) (u ◃ x); let t₂ := sPair rep hrep u x
  change (g * s₁) * (g * s₂) = (g * t₁) * (g * t₂)
  calc
    (g * s₁) * (g * s₂) = g * (s₁ * g) * s₂ := by simp only [mul_assoc]
    _ = g * (g * s₁) * s₂ := by rw [hc1.symm.eq]
    _ = (g * g) * (s₁ * s₂) := by simp only [mul_assoc]
    _ = (g * g) * (t₁ * t₂) := by rw [sPair_mul_sPair]
    _ = g * ((g * t₁) * t₂) := by simp only [mul_assoc]
    _ = g * ((t₁ * g) * t₂) := by rw [hc2.eq]
    _ = (g * t₁) * (g * t₂) := by simp only [mul_assoc]

private noncomputable def orbitOf (rep : Orbit Q → Q) (𝒪 : Orbit Q) :
    Additive (Group.Abelianization (StabKer Q (rep 𝒪))) →+ EisSum Q rep :=
  @DirectSum.of _ (fun 𝒪' ↦ Additive (Group.Abelianization (StabKer Q (rep 𝒪')))) _
    (Classical.decEq _) 𝒪

private theorem orbitOf_eq_directSumOf (dec : DecidableEq (Orbit Q)) (rep : Orbit Q → Q)
    (𝒪 : Orbit Q) (a : Additive (Group.Abelianization (StabKer Q (rep 𝒪)))) :
    orbitOf rep 𝒪 a = @DirectSum.of _ _ _ dec 𝒪 a := by
  ext 𝒪'; dsimp only [orbitOf]
  rw [@DirectSum.of_apply _ _ _ (Classical.decEq _), @DirectSum.of_apply _ _ _ dec]
  by_cases h𝒪 : 𝒪 = 𝒪'
  · subst h𝒪; split_ifs <;> rfl
  · split_ifs; rfl

private theorem orbitOf_congr {rep : Orbit Q → Q} {𝒪₁ 𝒪₂ : Orbit Q} (h : 𝒪₁ = 𝒪₂)
    {g₁ : StabKer Q (rep 𝒪₁)} {g₂ : StabKer Q (rep 𝒪₂)} (hg : g₁.val = g₂.val) :
    orbitOf rep 𝒪₁ (Additive.ofMul (Group.Abelianization.of g₁)) =
      orbitOf rep 𝒪₂ (Additive.ofMul (Group.Abelianization.of g₂)) := by
  subst h; congr 3; exact Subtype.ext hg

private noncomputable def forwardC2ModB2 (rep : Orbit Q → Q)
    (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪) : c2ModB2 Q →+ EisSum Q rep :=
  let gen : Q × Q → EisSum Q rep := fun p ↦ orbitOf rep (Quotient.mk _ p.2)
    (Additive.ofMul (Group.Abelianization.of ⟨fPair rep hrep p.1 p.2, fPair_mem rep hrep p.1 p.2⟩))
  let l1 : (Q × Q →₀ ℤ) →ₗ[ℤ] EisSum Q rep := Finsupp.lift (EisSum Q rep) ℤ (Q × Q) gen
  let l2 : quandleChainTwo Q →ₗ[ℤ] EisSum Q rep :=
    (degenSubmoduleTwo Q).liftQ l1 (by
      rw [degenSubmoduleTwo, Submodule.span_le]; rintro _ ⟨x, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, l1, lift_single, one_zsmul]
      have h1 : (⟨fPair rep hrep x x, fPair_mem rep hrep x x⟩ :
          StabKer Q (rep (Quotient.mk _ x))) = 1 := Subtype.ext (fPair_diag rep hrep x)
      simp only [gen, h1, map_one, ofMul_one, map_zero])
  ((LinearMap.range (quandleBoundaryThree Q)).liftQ l2 (by
    rintro _ ⟨w, rfl⟩; obtain ⟨c, rfl⟩ := quandleChainThreeMk_surjective Q w
    rw [quandleBoundaryThree_mk]
    refine LinearMap.congr_fun (show l1.comp (Rack.rackBoundaryThree Q) = 0 by
      apply Finsupp.lhom_ext'; rintro ⟨u, v, x⟩; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Rack.rackBoundaryThree_single,
        map_sub, map_add, LinearMap.zero_apply, l1, lift_single, one_zsmul]
      have ho1 : (Quotient.mk _ (v ◃ x) : Orbit Q) = Quotient.mk _ x := orb_act
      have ho2 : (Quotient.mk _ (u ◃ x) : Orbit Q) = Quotient.mk _ x := orb_act
      have hm1 : fPair rep hrep u (v ◃ x) ∈ StabKer Q (rep (Quotient.mk _ x)) := by
        simpa only [ho1] using fPair_mem rep hrep u (v ◃ x)
      have hm2 : fPair rep hrep (u ◃ v) (u ◃ x) ∈ StabKer Q (rep (Quotient.mk _ x)) := by
        simpa only [ho2] using fPair_mem rep hrep (u ◃ v) (u ◃ x)
      dsimp only [gen]
      rw [orbitOf_congr ho1 (g₂ := ⟨fPair rep hrep u (v ◃ x), hm1⟩) rfl,
        orbitOf_congr ho2 (g₂ := ⟨fPair rep hrep (u ◃ v) (u ◃ x), hm2⟩) rfl,
        sub_sub, ← map_add (orbitOf _ _), ← map_add (orbitOf _ _),
        ← ofMul_mul, ← ofMul_mul, ← map_mul, ← map_mul, sub_eq_zero]
      congr 3; exact Subtype.ext (fPair_boundaryThree rep hrep u v x)) c)).toAddMonoidHom

private theorem forwardC2ModB2_cl (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (y x : Q) :
    forwardC2ModB2 rep hrep (cl Q (y, x)) =
      orbitOf rep (Quotient.mk _ x)
        (Additive.ofMul (Group.Abelianization.of ⟨fPair rep hrep y x,
          fPair_mem rep hrep y x⟩)) := by
  change (Finsupp.lift _ ℤ (Q × Q) _) (Finsupp.single (y, x) 1) = _
  rw [lift_single, one_zsmul]

private noncomputable def inverseOrbitHom (rep : Orbit Q → Q) (𝒪 : Orbit Q) :
    Additive (Group.Abelianization (StabKer Q (rep 𝒪))) →+ LinearMap.ker (d2C Q) :=
  MonoidHom.toAdditiveLeft
    (Group.Abelianization.lift
      { toFun := fun g ↦ Multiplicative.ofAdd ⟨(cHom Q g.val).left.toAdd (rep 𝒪), by
          rw [LinearMap.mem_ker, d2C_cHom_left,
            (Rack.mem_envelStabilizer_iff.mp (Subgroup.inv_mem _ g.property.1)), sub_self]⟩
        map_one' := Multiplicative.toAdd.injective (Subtype.ext (by simp))
        map_mul' := fun g₁ g₂ ↦ Multiplicative.toAdd.injective (Subtype.ext (by
          change (cHom Q (g₁.val * g₂.val)).left.toAdd (rep 𝒪) =
            (cHom Q g₁.val).left.toAdd (rep 𝒪) + (cHom Q g₂.val).left.toAdd (rep 𝒪)
          rw [cHom_mul_left, Rack.mem_envelStabilizer_iff.mp
              (Subgroup.inv_mem _ g₁.property.1)])) })

private theorem inverseOrbitHom_of (rep : Orbit Q → Q) (𝒪 : Orbit Q) (g : StabKer Q (rep 𝒪)) :
    (inverseOrbitHom rep 𝒪 (Additive.ofMul (Group.Abelianization.of g))).val =
      (cHom Q g.val).left.toAdd (rep 𝒪) := rfl

private noncomputable def cocycleVal (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (g : Rack.EnvelGroup Q) (x : Q) : StabKer Q (rep (Quotient.mk _ x)) :=
  ⟨(Rack.toEnvelGroup Q (rep (Quotient.mk _ x))) ^ (-(Rack.envelAugmentation Q g).toAdd) *
      (repSection rep hrep x)⁻¹ * g * repSection rep hrep (Rack.envelAction g⁻¹ x),
    by
      have horb : (Quotient.mk _ (Rack.envelAction g⁻¹ x) : Orbit Q) = Quotient.mk _ x :=
        orb_envelAction g⁻¹ x
      rw [Subgroup.mem_inf, Rack.mem_envelStabilizer_iff, MonoidHom.mem_ker]; refine ⟨?_, ?_⟩
      · rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply]
        have hr1 : Rack.envelAction (repSection rep hrep (Rack.envelAction g⁻¹ x))
            (rep (Quotient.mk _ x)) = Rack.envelAction g⁻¹ x := by
          simpa only [horb] using envelAction_repSection rep hrep (Rack.envelAction g⁻¹ x)
        rw [hr1, envelAction_mul_inv, envelAction_inv_eq (envelAction_repSection rep hrep x)]
        exact Subgroup.zpow_mem (Rack.envelStabilizer Q _) (toEnvelGroup_mem_envelStabilizer _) _
      · have hk1 := MonoidHom.mem_ker.mp (repSection_mem_ker rep hrep x)
        have hk2 := MonoidHom.mem_ker.mp (repSection_mem_ker rep hrep (Rack.envelAction g⁻¹ x))
        rw [map_mul, map_mul, map_mul, map_inv, hk1, hk2, inv_one, mul_one, mul_one]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, Rack.envelAugmentation_toEnvelGroup_zpow, toAdd_one]; omega⟩

private theorem cocycleVal_one (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (x : Q) : cocycleVal rep hrep 1 x = 1 :=
  Subtype.ext (by simp [cocycleVal])

private theorem cocycleVal_mul (rep : Orbit Q → Q) (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪)
    (u v : Rack.EnvelGroup Q) (x : Q) :
    (cocycleVal rep hrep (u * v) x).val =
      (cocycleVal rep hrep u x).val * (cocycleVal rep hrep v (Rack.envelAction u⁻¹ x)).val := by
  let a₀ := rep (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x)
  have horb : (Quotient.mk _ (Rack.envelAction u⁻¹ x) : Orbit Q) = Quotient.mk _ x :=
    orb_envelAction u⁻¹ x
  have hcomm : Commute (Rack.toEnvelGroup Q a₀ ^ (-(Rack.envelAugmentation Q v).toAdd))
      (cocycleVal rep hrep u x).val :=
    (Rack.commute_toEnvelGroup_of_mem_envelStabilizer
      (cocycleVal rep hrep u x).property.1).symm.zpow_left _
  let kv := Rack.toEnvelGroup Q a₀ ^ (-(Rack.envelAugmentation Q v).toAdd)
  let ku := Rack.toEnvelGroup Q a₀ ^ (-(Rack.envelAugmentation Q u).toAdd)
  let cu := ku * (repSection rep hrep x)⁻¹ * u * repSection rep hrep (Rack.envelAction u⁻¹ x)
  have hswap : kv * cu = cu * kv := hcomm.eq
  dsimp only [cocycleVal]; rw [congrArg rep horb]
  change Rack.toEnvelGroup Q a₀ ^ (-(Rack.envelAugmentation Q (u * v)).toAdd) *
      (repSection rep hrep x)⁻¹ * (u * v) * repSection rep hrep (Rack.envelAction (u * v)⁻¹ x) =
    cu * (kv * (repSection rep hrep (Rack.envelAction u⁻¹ x))⁻¹ * v *
      repSection rep hrep (Rack.envelAction v⁻¹ (Rack.envelAction u⁻¹ x)))
  rw [map_mul, toAdd_mul, neg_add, add_comm, zpow_add, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
  have h1 : (kv * ku) * (repSection rep hrep x)⁻¹ * (u * v) *
        repSection rep hrep (Rack.envelAction v⁻¹ (Rack.envelAction u⁻¹ x)) =
      kv * cu * ((repSection rep hrep (Rack.envelAction u⁻¹ x))⁻¹ * v *
        repSection rep hrep (Rack.envelAction v⁻¹ (Rack.envelAction u⁻¹ x))) := by
    dsimp only [cu, kv, ku]; group
  have h2 : (cu * kv) * ((repSection rep hrep (Rack.envelAction u⁻¹ x))⁻¹ * v *
        repSection rep hrep (Rack.envelAction v⁻¹ (Rack.envelAction u⁻¹ x))) =
      cu * (kv * (repSection rep hrep (Rack.envelAction u⁻¹ x))⁻¹ * v *
        repSection rep hrep (Rack.envelAction v⁻¹ (Rack.envelAction u⁻¹ x))) := by
    dsimp only [cu, kv, ku]; group
  rw [h1, hswap, h2]

private theorem forwardC2ModB2_cHom_left (rep : Orbit Q → Q)
    (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪) (g : Rack.EnvelGroup Q) (x : Q) :
    forwardC2ModB2 rep hrep ((cHom Q g).left.toAdd x) =
      orbitOf rep (Quotient.mk _ x)
        (Additive.ofMul (Group.Abelianization.of (cocycleVal rep hrep g x))) := by
  have hg : g ∈ Subgroup.closure (Set.range (Rack.toEnvelGroup Q)) := by
    rw [Rack.EnvelGroup.closure_range_toEnvelGroup]; trivial
  revert x
  induction hg using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨y, rfl⟩ := hw; intro x
    rw [cHom_toEnvelGroup_left, forwardC2ModB2_cl]
    have horb : (Quotient.mk _ (y ◃⁻¹ x) : Orbit Q) = Quotient.mk _ x := by
      have h := orb_act (x := y ◃⁻¹ x) (y := y); rw [Rack.act_invAct_eq] at h; exact h.symm
    have hyx : Rack.envelAction (Rack.toEnvelGroup Q y) (y ◃⁻¹ x) = x := by
      rw [Rack.envelAction_prop, Rack.act_invAct_eq]
    refine orbitOf_congr horb ?_
    simp only [cocycleVal, fPair, sPair, Rack.toAdd_envelAugmentation_toEnvelGroup, zpow_neg,
      zpow_one, Rack.act_invAct_eq, envelAction_inv_eq hyx, horb]
    change _ = _ * (Rack.toEnvelGroup Q y) * _; group
  | one => intro x; simp [cocycleVal_one]
  | mul u v _ _ ihu ihv =>
    intro x; rw [cHom_mul_left, map_add, ihu x, ihv (Rack.envelAction u⁻¹ x)]
    have horb := orb_envelAction u⁻¹ x
    have hm : (cocycleVal rep hrep v (Rack.envelAction u⁻¹ x)).val ∈
        StabKer Q (rep (Quotient.mk _ x)) := by
      simpa only [horb] using (cocycleVal rep hrep v (Rack.envelAction u⁻¹ x)).property
    rw [orbitOf_congr horb (g₂ := ⟨_, hm⟩) rfl, ← map_add (orbitOf _ _), ← ofMul_mul, ← map_mul]
    exact orbitOf_congr rfl (cocycleVal_mul rep hrep u v x).symm
  | inv u _ ihu =>
    intro x; rw [cHom_inv_left, map_neg, ihu (Rack.envelAction u x)]
    have horb := orb_envelAction u x
    have hm : (cocycleVal rep hrep u (Rack.envelAction u x)).val ∈
        StabKer Q (rep (Quotient.mk _ x)) := by
      simpa only [horb] using (cocycleVal rep hrep u (Rack.envelAction u x)).property
    rw [orbitOf_congr horb (g₂ := ⟨_, hm⟩) rfl, neg_eq_iff_add_eq_zero,
      ← map_add (orbitOf _ _), ← ofMul_mul, ← map_mul]
    have hprod : (⟨_, hm⟩ * cocycleVal rep hrep u⁻¹ x : StabKer Q (rep (Quotient.mk _ x))) = 1 := by
      apply Subtype.ext
      have hmul := cocycleVal_mul rep hrep u u⁻¹ (Rack.envelAction u x)
      rw [mul_inv_cancel, cocycleVal_one, envelAction_inv_eq rfl] at hmul; exact hmul.symm
    rw [hprod, map_one, ofMul_one, map_zero]

end

/-- **Eisermann's Theorem.** For any quandle `Q` and section `rep` picking one representative in
each `Rack.innerAutSubgroup Q`-orbit, `Quandle.SecondHomology Q` is isomorphic to the direct sum
over orbits `𝒪` of the abelianizations of
`Rack.envelStabilizer Q (rep 𝒪) ⊓ (Rack.envelAugmentation Q).ker`. -/
noncomputable def eisermannSecondHomologyEquiv (Q : Type*) [Quandle Q]
    (rep : MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q → Q)
    (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪) :
    SecondHomology Q ≃+
      ⨁ 𝒪, Additive (Group.Abelianization
        ↥(Rack.envelStabilizer Q (rep 𝒪) ⊓ (Rack.envelAugmentation Q).ker)) := by
  classical
  let fwd : SecondHomology Q →+
      ⨁ 𝒪, Additive (Group.Abelianization
        ↥(Rack.envelStabilizer Q (rep 𝒪) ⊓ (Rack.envelAugmentation Q).ker)) :=
    (forwardC2ModB2 rep hrep).comp
      ((AddSubgroup.subtype (LinearMap.ker (d2C Q)).toAddSubgroup).comp
        (secondHomologyEquivKerD2C Q).toAddMonoidHom)
  let inv : (⨁ 𝒪, Additive (Group.Abelianization
      ↥(Rack.envelStabilizer Q (rep 𝒪) ⊓ (Rack.envelAugmentation Q).ker))) →+
      SecondHomology Q :=
    ((secondHomologyEquivKerD2C Q).symm.toAddMonoidHom).comp
      (DirectSum.toAddMonoid (inverseOrbitHom rep))
  refine { fwd with invFun := inv, left_inv := ?_, right_inv := ?_ }
  · intro x; obtain ⟨z, rfl⟩ := SecondHomology.mk_surjective x
    obtain ⟨w, hw⟩ := quandleChainTwoMk_surjective Q z.val
    have hbound : Rack.rackBoundaryTwo Q w = 0 := by
      have hz := mem_quandleTwoCycles_iff.mp z.property; rwa [← hw, quandleBoundaryTwo_mk] at hz
    let γ : Q → c2ModB2 Q := fun u ↦ (cHom Q (repSection rep hrep u)).left.toAdd u
    let evalInv : (⨁ 𝒪, Additive (Group.Abelianization
        ↥(Rack.envelStabilizer Q (rep 𝒪) ⊓ (Rack.envelAugmentation Q).ker))) →+ c2ModB2 Q :=
      (AddSubgroup.subtype (LinearMap.ker (d2C Q)).toAddSubgroup).comp
        (DirectSum.toAddMonoid (inverseOrbitHom rep))
    have heval_pair (y u : Q) :
        evalInv (forwardC2ModB2 rep hrep (cl Q (y, u))) = cl Q (y, u) + (γ u - γ (y ◃ u)) := by
      rw [forwardC2ModB2_cl, show evalInv (orbitOf rep (Quotient.mk _ u) _) =
          (inverseOrbitHom rep (Quotient.mk _ u) _).val from by
        change (DirectSum.toAddMonoid (inverseOrbitHom rep) (orbitOf rep _ _)).val = _
        rw [orbitOf_eq_directSumOf, DirectSum.toAddMonoid_of], inverseOrbitHom_of]
      let a₀ := rep (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) u)
      have hact : rep (Quotient.mk _ (y ◃ u)) = a₀ := congrArg rep orb_act
      dsimp only
      rw [fPair, sPair, mul_assoc, cHom_mul_left, cHom_mul_left, cHom_inv_left, cHom_inv_left]
      have h1 : Rack.envelAction ((Rack.toEnvelGroup Q a₀)⁻¹)⁻¹ a₀ = a₀ := by
        simp [Rack.envelAction_prop]
      have h2 : Rack.envelAction (Rack.toEnvelGroup Q a₀) a₀ = a₀ := by
        simp [Rack.envelAction_prop]
      have h3 : Rack.envelAction (repSection rep hrep (y ◃ u)) a₀ = y ◃ u := by
        simpa only [hact] using envelAction_repSection rep hrep (y ◃ u)
      have h4 : (cHom Q (Rack.toEnvelGroup Q a₀)).left.toAdd a₀ = 0 := by
        rw [cHom_toEnvelGroup_left, fix_inv, cl_diag]
      have h5 : (cHom Q (Rack.toEnvelGroup Q y * repSection rep hrep u)).left.toAdd (y ◃ u) =
          cl Q (y, u) + γ u := by
        rw [cHom_mul_left, cHom_toEnvelGroup_left, Rack.invAct_act_eq,
          envelAction_inv_eq (Rack.envelAction_prop y u)]
      rw [h1, h2, h4, inv_inv, h3, h5]
      change -0 + (-γ (y ◃ u) + (cl Q (y, u) + γ u)) = cl Q (y, u) + (γ u - γ (y ◃ u)); abel
    have heval_chain (v : Q × Q →₀ ℤ) :
        evalInv (forwardC2ModB2 rep hrep (qC Q (quandleChainTwoMk Q v))) =
          qC Q (quandleChainTwoMk Q v) -
            (Finsupp.lift (c2ModB2 Q) ℤ Q γ) (Rack.rackBoundaryTwo Q v) := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b iha ihb => simp only [map_add, iha, ihb]; abel
      | single p k =>
        rcases p with ⟨y, u⟩
        have h1 : qC Q (quandleChainTwoMk Q (Finsupp.single (y, u) k)) = k • cl Q (y, u) := by
          rw [show Finsupp.single (y, u) k = k • Finsupp.single (y, u) (1 : ℤ) by
            simp [Finsupp.smul_single], map_zsmul, map_zsmul]; rfl
        rw [h1, map_zsmul, map_zsmul, heval_pair, Rack.rackBoundaryTwo_single, map_sub,
          lift_single, lift_single]
        simp only [smul_add, smul_sub]; abel
    apply (secondHomologyEquivKerD2C Q).injective; apply Subtype.ext
    dsimp only [inv]; rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      secondHomologyEquivKerD2C_symm_val]
    change evalInv
        (forwardC2ModB2 rep hrep (secondHomologyEquivKerD2C Q (secondHomologyMk Q z)).val) =
      (secondHomologyEquivKerD2C Q (secondHomologyMk Q z)).val
    rw [secondHomologyEquivKerD2C_mk, ← hw, heval_chain, hbound, map_zero, sub_zero]
  · intro d
    have hcomp : fwd.comp inv = AddMonoidHom.id _ := by
      apply DirectSum.addHom_ext; intro 𝒪 a
      induction a using Additive.rec with
      | ofMul x =>
        refine QuotientGroup.induction_on x fun g ↦ ?_
        change fwd (inv (DirectSum.of _ 𝒪 (Additive.ofMul (Group.Abelianization.of g)))) =
          DirectSum.of _ 𝒪 (Additive.ofMul (Group.Abelianization.of g))
        dsimp only [fwd, inv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddSubgroup.coe_subtype]
        rw [DirectSum.toAddMonoid_of, secondHomologyEquivKerD2C_symm_val, inverseOrbitHom_of,
          forwardC2ModB2_cHom_left, ← orbitOf_eq_directSumOf]
        refine orbitOf_congr (hrep 𝒪) ?_
        have hk : Rack.envelAugmentation Q g.val = 1 := MonoidHom.mem_ker.mp g.property.2
        have hinv : Rack.envelAction g.val⁻¹ (rep 𝒪) = rep 𝒪 := Subgroup.inv_mem _ g.property.1
        simp only [cocycleVal, hk, toAdd_one, neg_zero, zpow_zero, one_mul, repSection_rep,
          inv_one, mul_one, hinv]
    exact DFunLike.congr_fun hcomp d

/-- Finite-orbit product form of Eisermann's theorem when the `Rack.innerAutSubgroup Q`-orbit
quotient is finite. -/
noncomputable def eisermannSecondHomologyEquivPi (Q : Type*) [Quandle Q]
    [Fintype (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)]
    (rep : MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q → Q)
    (hrep : ∀ 𝒪, Quotient.mk _ (rep 𝒪) = 𝒪) :
    SecondHomology Q ≃+
      ∀ 𝒪, Additive (Group.Abelianization
        ↥(Rack.envelStabilizer Q (rep 𝒪) ⊓ (Rack.envelAugmentation Q).ker)) :=
  (eisermannSecondHomologyEquiv Q rep hrep).trans
    { DirectSum.coeFnAddMonoidHom _ with
      invFun := fun f ↦ (DFinsupp.equivFunOnFintype (β := fun 𝒪 ↦ Additive (Group.Abelianization
        ↥(Rack.envelStabilizer Q (rep 𝒪) ⊓ (Rack.envelAugmentation Q).ker)))).symm f
      left_inv := fun d ↦ by ext 𝒪; rfl
      right_inv := fun f ↦ by ext 𝒪; rfl }

end Eisermann
end Quandle

namespace Rack.IsConnected
open Quandle

/-- **Eisermann's Theorem for connected quandles.** On a connected quandle `Q`, for any basepoint
`a : Q`, `Quandle.SecondHomology Q` is isomorphic to the abelianization of
`Rack.envelStabilizer Q a ⊓ (Rack.envelAugmentation Q).ker`. -/
noncomputable def eisermannSecondHomologyEquiv {Q : Type*} [Quandle Q] (hQ : IsConnected Q)
    (a : Q) :
    SecondHomology Q ≃+
      Additive (Group.Abelianization ↥(envelStabilizer Q a ⊓ (envelAugmentation Q).ker)) := by
  classical
  have horb : ∀ 𝒪 : MulAction.orbitRel.Quotient (innerAutSubgroup Q) Q,
      Quotient.mk _ a = 𝒪 := fun 𝒪 ↦ Quotient.inductionOn 𝒪 fun x ↦ by
    obtain ⟨g, hg⟩ := hQ.2.exists_smul_eq x a; exact Quotient.sound ⟨g, hg⟩
  let o₀ : MulAction.orbitRel.Quotient (innerAutSubgroup Q) Q := Quotient.mk _ a
  exact (Quandle.eisermannSecondHomologyEquiv Q (fun _ ↦ a) horb).trans
    { toFun := fun d ↦ d o₀
      invFun := fun v ↦ DirectSum.of _ o₀ v
      left_inv := fun d ↦ by
        ext 𝒪; have h𝒪 : 𝒪 = o₀ := (horb 𝒪).symm.trans (horb o₀); subst h𝒪
        simp [DirectSum.of_eq_same]
      right_inv := fun v ↦ by simp [DirectSum.of_eq_same]
      map_add' := fun _ _ ↦ rfl }

end Rack.IsConnected

/-! ### Concrete Examples and Non-Vacuity Witnesses -/

namespace Quandle
section Examples

/-- For any type `X`, `SecondHomology (Shelf.Trivial X)` is isomorphic to the free abelian group
on off-diagonal pairs `{ p : X × X // p.1 ≠ p.2 }`. -/
noncomputable def secondHomologyTrivialEquiv (X : Type*) :
    SecondHomology (Shelf.Trivial X) ≃+ ({ p : X × X // p.1 ≠ p.2 } →₀ ℤ) := by
  classical
  have hb2 : quandleBoundaryTwo (Shelf.Trivial X) = 0 := by
    apply Submodule.linearMap_qext; apply Finsupp.lhom_ext; intro ⟨x, y⟩ c
    simp [← quandleChainTwoMk_def]
  have hb3 : quandleBoundaryThree (Shelf.Trivial X) = 0 := by
    apply Submodule.linearMap_qext; apply Finsupp.lhom_ext; intro ⟨x, y, z⟩ c
    simp only [LinearMap.comp_apply, ← quandleChainThreeMk_def, quandleBoundaryThree_mk,
      Rack.rackBoundaryThree_single, Shelf.Trivial.act_eq, LinearMap.zero_apply]
    rw [show Finsupp.single (x, z) c + Finsupp.single (y, z) c -
      Finsupp.single (y, z) c - Finsupp.single (x, z) c = 0 by abel, map_zero]
  let fwdChain : quandleChainTwo (Shelf.Trivial X) →ₗ[ℤ] ({ p : X × X // p.1 ≠ p.2 } →₀ ℤ) :=
    (degenSubmoduleTwo (Shelf.Trivial X)).liftQ
      (Finsupp.lift ({ p : X × X // p.1 ≠ p.2 } →₀ ℤ) ℤ (Shelf.Trivial X × Shelf.Trivial X)
        fun p ↦ if h : p.1.val = p.2.val then 0 else Finsupp.single ⟨(p.1.val, p.2.val), h⟩ 1)
      (by rw [degenSubmoduleTwo, Submodule.span_le]; rintro _ ⟨x, rfl⟩; simp)
  let invChain : ({ p : X × X // p.1 ≠ p.2 } →₀ ℤ) →ₗ[ℤ] quandleChainTwo (Shelf.Trivial X) :=
    Finsupp.lift _ ℤ { p : X × X // p.1 ≠ p.2 } fun p ↦
      quandleChainTwoMk (Shelf.Trivial X) (Finsupp.single (.ofVal p.val.1, .ofVal p.val.2) 1)
  let fwdHom : SecondHomology (Shelf.Trivial X) →+ ({ p : X × X // p.1 ≠ p.2 } →₀ ℤ) :=
    ((quandleTwoBoundaries (Shelf.Trivial X)).liftQ
      (fwdChain.comp (quandleTwoCycles (Shelf.Trivial X)).subtype)
      (fun z hz ↦ by
        obtain ⟨w, hw⟩ := mem_quandleTwoBoundaries_iff.mp hz
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← hw, hb3,
          LinearMap.zero_apply, map_zero])).toAddMonoidHom
  refine
    { fwdHom with
      invFun := fun f ↦ secondHomologyMk (Shelf.Trivial X) ⟨invChain f, by
        rw [mem_quandleTwoCycles_iff, hb2, LinearMap.zero_apply]⟩
      left_inv := fun x ↦ by
        obtain ⟨z, rfl⟩ := SecondHomology.mk_surjective x
        rw [← sub_eq_zero, ← map_sub, SecondHomology.mk_eq_zero_iff, mem_quandleTwoBoundaries_iff,
          hb3, LinearMap.range_zero, Submodule.mem_bot, Submodule.coe_sub, sub_eq_zero]
        refine LinearMap.congr_fun (show invChain.comp fwdChain = LinearMap.id by
          apply Submodule.linearMap_qext; apply Finsupp.lhom_ext'; rintro ⟨x, y⟩
          apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
            ← quandleChainTwoMk_def]
          have hfwd : fwdChain (quandleChainTwoMk (Shelf.Trivial X) (Finsupp.single (x, y) 1)) =
              if h : x.val = y.val then 0 else Finsupp.single ⟨(x.val, y.val), h⟩ 1 := by
            change (Finsupp.lift _ ℤ _ _) (Finsupp.single (x, y) 1) = _; rw [lift_single, one_zsmul]
          rw [hfwd]; split_ifs with hxy
          · rw [map_zero, show x = y from Shelf.Trivial.ext hxy, quandleChainTwoMk_single_diag]
          · change (Finsupp.lift _ ℤ _ _)
              (Finsupp.single (⟨(x.val, y.val), hxy⟩ : { p : X × X // p.1 ≠ p.2 }) 1) = _
            rw [lift_single, one_zsmul]) z.val
      right_inv := fun f ↦ by
        refine LinearMap.congr_fun (show fwdChain.comp invChain = LinearMap.id by
          apply Finsupp.lhom_ext'; rintro ⟨⟨a, b⟩, hab⟩; apply LinearMap.ext_ring
          let q : { p : X × X // p.1 ≠ p.2 } := ⟨(a, b), hab⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
          have hi : invChain (Finsupp.single q 1) =
              quandleChainTwoMk (Shelf.Trivial X) (Finsupp.single (.ofVal a, .ofVal b) 1) := by
            change (Finsupp.lift _ ℤ _ _) (Finsupp.single q 1) = _; rw [lift_single, one_zsmul]
          rw [hi]; change (Finsupp.lift _ ℤ _ _) (Finsupp.single _ 1) = _
          rw [lift_single, one_zsmul]; simp [hab]) f }

/-- Explicit computation $H_2^{\mathrm{Q}}(\mathrm{Trivial}(\mathrm{Fin}\ 2)) \simeq+
(\mathrm{Fin}\ 2 \to \mathbb{Z}) \cong \mathbb{Z}^2$. -/
noncomputable def secondHomologyTrivialFinTwoEquiv :
    SecondHomology (Shelf.Trivial (Fin 2)) ≃+ (Fin 2 → ℤ) :=
  let q₀ : { p : Fin 2 × Fin 2 // p.1 ≠ p.2 } := ⟨(0, 1), by decide⟩
  let q₁ : { p : Fin 2 × Fin 2 // p.1 ≠ p.2 } := ⟨(1, 0), by decide⟩
  have hne : q₀ ≠ q₁ := by decide
  (secondHomologyTrivialEquiv (Fin 2)).trans
    { toFun := fun c i ↦ if i = 0 then c q₀ else c q₁
      invFun := fun f ↦ f 0 • Finsupp.single q₀ (1 : ℤ) + f 1 • Finsupp.single q₁ (1 : ℤ)
      left_inv := fun c ↦ by
        ext ⟨⟨a, b⟩, hab⟩
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · exact absurd (ha.trans hb.symm) hab
        · have hb1 : b = 1 := Fin.ext (by omega); subst ha hb1
          change (c q₀ • Finsupp.single q₀ (1 : ℤ) + c q₁ • Finsupp.single q₁ (1 : ℤ)) q₀ = c q₀
          simp [hne.symm]
        · have ha1 : a = 1 := Fin.ext (by omega); subst ha1 hb
          change (c q₀ • Finsupp.single q₀ (1 : ℤ) + c q₁ • Finsupp.single q₁ (1 : ℤ)) q₁ = c q₁
          simp [hne]
        · have ha1 : a = 1 := Fin.ext (by omega); have hb1 : b = 1 := Fin.ext (by omega)
          exact absurd (ha1.trans hb1.symm) hab
      right_inv := fun f ↦ by
        funext i; by_cases hi : i = 0
        · subst hi; simp [hne.symm]
        · have hi1 : i = 1 := Fin.ext (by omega); subst hi1; simp [hne]
      map_add' := fun _ _ ↦ by funext i; by_cases hi : i = 0 <;> simp [hi] }

/-- The second homology group $H_2^{\mathrm{Q}}(\mathrm{Trivial}(\mathrm{Fin}\ 2))$ is
nontrivial. -/
instance instNontrivialSecondHomologyTrivialFinTwo :
    Nontrivial (SecondHomology (Shelf.Trivial (Fin 2))) :=
  secondHomologyTrivialFinTwoEquiv.symm.injective.nontrivial

/-- Any subsingleton quandle has trivial second quandle homology. -/
instance instSubsingletonSecondHomologyOfSubsingleton (Q : Type*) [Quandle Q] [Subsingleton Q] :
    Subsingleton (SecondHomology Q) := by
  have hchain : Subsingleton (quandleChainTwo Q) := ⟨fun x y ↦ by
    obtain ⟨u, rfl⟩ := quandleChainTwoMk_surjective Q x
    obtain ⟨v, rfl⟩ := quandleChainTwoMk_surjective Q y
    have h0 : quandleChainTwoMk Q = 0 := by
      apply Finsupp.lhom_ext'; rintro ⟨a, b⟩; apply LinearMap.ext_ring
      simp [Subsingleton.elim a b]
    rw [h0]; simp⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := SecondHomology.mk_surjective x
  obtain ⟨v, rfl⟩ := SecondHomology.mk_surjective y
  congr 2; exact Subsingleton.elim u v

/-- The one-element trivial quandle has trivial second quandle homology. -/
instance instSubsingletonSecondHomologyTrivialUnit :
    Subsingleton (SecondHomology (Shelf.Trivial Unit)) := inferInstance

/-- The second homology group $H_2^{\mathrm{Q}}(R_4)$ of the four-element dihedral quandle is
nontrivial, witnessed by pairing $(0, 1) + (0, 3)$ with `Quandle.dihedralFourCocycle`. -/
instance instNontrivialSecondHomologyDihedralFour :
    Nontrivial (SecondHomology (Dihedral 4)) := by
  let x₀ := Dihedral.ofZMod (0 : ZMod 4)
  let x₁ := Dihedral.ofZMod (1 : ZMod 4)
  let x₃ := Dihedral.ofZMod (3 : ZMod 4)
  have h01 : x₀ ◃ x₁ = x₃ := congrArg Dihedral.ofZMod (by decide)
  have h03 : x₀ ◃ x₃ = x₁ := congrArg Dihedral.ofZMod (by decide)
  let c : Dihedral 4 × Dihedral 4 →₀ ℤ := Finsupp.single (x₀, x₁) 1 + Finsupp.single (x₀, x₃) 1
  have hc : quandleChainTwoMk (Dihedral 4) c ∈ quandleTwoCycles (Dihedral 4) := by
    rw [mem_quandleTwoCycles_iff, quandleBoundaryTwo_mk]
    simp only [c, map_add, Rack.rackBoundaryTwo_single, h01, h03]; abel
  let h : SecondHomology (Dihedral 4) := secondHomologyMk (Dihedral 4) ⟨_, hc⟩
  refine ⟨⟨h, 0, fun h0 ↦ ?_⟩⟩
  have hpair := congrArg
    (secondHomologyPairing (Dihedral 4) (ZMod 2) (quandleH2Class _ _ dihedralFourCocycleElem)) h0
  rw [map_zero, secondHomologyPairing_class_mk,
    ← Finsupp.lift_apply (M := ZMod 2) (R := ℤ) (X := Dihedral 4 × Dihedral 4),
    map_add, lift_single, lift_single, one_smul, one_smul] at hpair
  have hv1 : dihedralFourCocycle (x₀, x₁) = (1 : ZMod 2) := by
    simp only [x₀, x₁, dihedralFourCocycle_ofZMod]; decide
  have hv3 : dihedralFourCocycle (x₀, x₃) = (0 : ZMod 2) := by
    simp only [x₀, x₃, dihedralFourCocycle_ofZMod]; decide
  change dihedralFourCocycle (x₀, x₁) + dihedralFourCocycle (x₀, x₃) = 0 at hpair
  rw [hv1, hv3, add_zero] at hpair; exact one_ne_zero hpair

end Examples
end Quandle

end

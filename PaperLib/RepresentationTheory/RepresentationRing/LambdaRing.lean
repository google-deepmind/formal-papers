module

public import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
public import PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Section
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Top
public import TauCeti.RepresentationTheory.ExteriorPower

import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Trace
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Exterior-Power λ-Structure and Adams Character Theorem on $R_k(G)$

Building on `PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing` and
`PaperLib.RepresentationTheory.RepresentationRing.Augmentation`, this module establishes the
equivariant Whitney sum isomorphism for exterior powers, the canonical exterior-power
`PreLambdaRing` structure on `TauCeti.repRing k G`, the universal Adams character formula in
arbitrary characteristic, and the characteristic-zero finite-group `IsAdamsLambdaRing` theorem:

1. **Equivariant Whitney sum isomorphism**: over any commutative ring $R$ and monoid $G$,
   `Representation.exteriorPowerProdEquiv` lifts `TauCeti.exteriorPower.prodEquivTensor` to the
   $R[G]$-equivariant isomorphism
   $\bigoplus_{i = 0}^n \bigl(\bigwedge_R^i M \otimes_R \bigwedge_R^{n - i} N\bigr)
   \xrightarrow{\sim} \bigwedge_R^n(M \times N)$.
2. **Canonical `PreLambdaRing` structure on $R_k(G)$**: `FDRep.exteriorPower` descends via
   `TauCeti.SplitK0.lift` to the unique `PreLambdaRing (TauCeti.repRing k G)` with
   $\lambda^n([V]) = \bigl[\bigwedge_k^n V\bigr]$, satisfying dimension vanishing for
   $n > \dim_k V$, virtual-dimension binomial evaluation
   $\varepsilon_{k, G}(\lambda^n([V])) = \binom{\dim_k V}{n}$ (`TauCeti.repRingRank_lambda_of`),
   and naturality under `TauCeti.repRingRes` (`repRingRes_lambda`, `repRingRes_adamsOp`).
3. **Universal Adams character law and characteristic-zero Adams $\lambda$-ring theorem**:
   combining the pre-$\lambda$-ring Newton recurrence with `LinearMap.trace_exteriorPower_map` and
   Newton's matrix trace identities proves
   $\chi_{k, G}(\psi^n(x))(g) = \chi_{k, G}(x)(g^n)$ (`TauCeti.repRingCharacter_adamsOp_apply`) for
   every field $k$, monoid $G$, and $n \ge 1$. For a finite group $G$ in characteristic zero,
   character injectivity upgrades `TauCeti.repRing k G` to an `IsAdamsLambdaRing` with exponent
   laws $\psi^{|G|}(x) = \varepsilon_{k, G}(x) \cdot 1$ (`TauCeti.repRing_adamsOp_natCard`) and
   $\psi^{|G| + 1}(x) = x$ (`TauCeti.repRing_adamsOp_natCard_add_one`).

## Main declarations

- `Representation.exteriorPowerProdEquiv`
- `FDRep.exteriorPower`, `FDRep.finrank_exteriorPower`, `FDRep.exteriorPowerZeroIso`,
  `FDRep.exteriorPowerOneIso`, `FDRep.exteriorPowerMapIso`, `FDRep.exteriorPowerActionResIso`,
  `FDRep.character_exteriorPower_eq_sign_coeff_reverse_charpoly`
- `TauCeti.repRing_exteriorPower_biprod`, `TauCeti.repRingLambdaLift`,
  `TauCeti.instPreLambdaRingRepRing`, `TauCeti.repRing_lambda_of`,
  `TauCeti.repRing_preLambdaRing_unique`, `TauCeti.repRing_lambda_of_eq_zero_of_finrank_lt`,
  `TauCeti.repRingRank_lambda_of`, `TauCeti.repRingRes_lambda`, `TauCeti.repRingRes_adamsOp`
- `TauCeti.repRingCharacter_adamsOp_apply`, `TauCeti.repRingCharacter_adamsOp_natCard_apply`,
  `TauCeti.instIsAdamsLambdaRingRepRing`, `TauCeti.repRing_adamsOp_natCard`,
  `TauCeti.repRing_adamsOp_natCard_add_one`, `TauCeti.isAdamsLambdaRing_repRing_rat_perm_fin_two`
-/

public section

open scoped TensorProduct DirectSum
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### Equivariant Whitney Sum Isomorphism -/

namespace Representation

section WhitneySum

variable {R G M N : Type*} [CommRing R] [Monoid G]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Equivariant Whitney sum isomorphism
$\bigoplus_{i = 0}^n \bigl(\bigwedge_R^i \rho \otimes_R \bigwedge_R^{n - i} \sigma\bigr)
\xrightarrow{\sim} \bigwedge_R^n (\rho \times \sigma)$ of representations over any commutative
ring $R$ and monoid $G$. -/
noncomputable def exteriorPowerProdEquiv (ρ : Representation R G M) (σ : Representation R G N)
    (n : ℕ) :
    (directSum fun i : Fin (n + 1) ↦ (ρ.exteriorPower i).tprod (σ.exteriorPower (n - i))).Equiv
      ((ρ.prod σ).exteriorPower n) :=
  Equiv.mk (TauCeti.exteriorPower.prodEquivTensor R M N n).symm fun g ↦
    LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Representation.exteriorPower_apply, Representation.directSum_apply,
        Representation.tprod_apply]
      have hprod : (ρ.prod σ) g = (ρ g).prodMap (σ g) :=
        LinearMap.ext fun _ ↦ rfl
      rw [hprod]
      exact (TauCeti.exteriorPower.map_prodMap_prodEquivTensor_symm (ρ g) (σ g) n y).symm

/-- Underlying $R$-linear equivalence of `Representation.exteriorPowerProdEquiv`. -/
@[simp, grind =]
theorem exteriorPowerProdEquiv_toLinearEquiv (ρ : Representation R G M) (σ : Representation R G N)
    (n : ℕ) :
    (exteriorPowerProdEquiv ρ σ n).toLinearEquiv =
      (TauCeti.exteriorPower.prodEquivTensor R M N n).symm := (rfl)

/-- Action of `Representation.exteriorPowerProdEquiv` on the $i$-th direct summand. -/
@[simp, grind =]
theorem exteriorPowerProdEquiv_lof (ρ : Representation R G M) (σ : Representation R G N)
    (n : ℕ) (i : Fin (n + 1)) (z : ⋀[R]^i M ⊗[R] ⋀[R]^(n - i) N) :
    exteriorPowerProdEquiv ρ σ n
      (DirectSum.lof R (Fin (n + 1))
        (fun j : Fin (n + 1) ↦ ⋀[R]^j M ⊗[R] ⋀[R]^(n - j) N) i z) =
      TauCeti.exteriorPower.wedgeTensor R M N i (n - i) n (by omega) z :=
  TauCeti.exteriorPower.prodEquivTensor_symm_lof n i z

end WhitneySum

end Representation

/-! ### Exterior Powers in `FDRep` and Representation-Ring λ-Structure -/

namespace FDRep

universe u v v'

section CommRing

variable {R : Type u} {G : Type v} {H : Type v'} [CommRing R] [Monoid G] [Monoid H]

/-- The $n$-th exterior power $\bigwedge_R^n V$ of $V \in \mathrm{FDRep}_R(G)$. -/
@[expose] noncomputable def exteriorPower (V : FDRep R G) (n : ℕ) : FDRep R G :=
  FDRep.of (Representation.exteriorPower V.ρ n)

/-- Unfolding `FDRep.exteriorPower`. -/
theorem exteriorPower_def (V : FDRep R G) (n : ℕ) :
    V.exteriorPower n = FDRep.of (Representation.exteriorPower V.ρ n) := (rfl)

/-- Underlying representation of `FDRep.exteriorPower`. -/
theorem exteriorPower_ρ (V : FDRep R G) (n : ℕ) :
    (V.exteriorPower n).ρ = Representation.exteriorPower V.ρ n := (rfl)

/-- Group action on `V.exteriorPower n` is the $n$-th exterior power of `V.ρ g`. -/
@[simp, grind =]
theorem exteriorPower_ρ_apply (V : FDRep R G) (n : ℕ) (g : G) :
    (V.exteriorPower n).ρ g = _root_.exteriorPower.map n (V.ρ g) :=
  Representation.exteriorPower_apply V.ρ n g

private noncomputable def isoOfEquiv {X Y : FDRep R G}
    (e : Representation.Equiv X.ρ Y.ρ) : X ≅ Y :=
  e.toLinearEquiv.toFDRepIso fun g x ↦ LinearMap.congr_fun (e.isIntertwining' g) x

/-- The zeroth exterior power $\bigwedge_R^0 V$ in `FDRep R G` is isomorphic to the tensor unit. -/
noncomputable def exteriorPowerZeroIso (V : FDRep R G) : V.exteriorPower 0 ≅ 𝟙_ (FDRep R G) :=
  isoOfEquiv (Representation.exteriorPowerZeroEquiv V.ρ)

/-- The first exterior power $\bigwedge_R^1 V$ in `FDRep R G` is isomorphic to $V$. -/
noncomputable def exteriorPowerOneIso (V : FDRep R G) : V.exteriorPower 1 ≅ V :=
  isoOfEquiv (Representation.exteriorPowerOneEquiv V.ρ)

/-- Isomorphic objects of `FDRep R G` have isomorphic exterior powers in every degree $n$. -/
noncomputable def exteriorPowerMapIso {V W : FDRep R G} (e : V ≅ W) (n : ℕ) :
    V.exteriorPower n ≅ W.exteriorPower n :=
  isoOfEquiv ((FDRep.isoToEquiv e).exteriorPower n)

/-- Restriction along $\varphi : G \to H$ commutes with `FDRep.exteriorPower` up to isomorphism. -/
noncomputable def exteriorPowerActionResIso (φ : G →* H) (V : FDRep R H) (n : ℕ) :
    (Action.res (FGModuleCat.{u} R) φ).obj (V.exteriorPower n) ≅
      FDRep.exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n :=
  LinearEquiv.toFDRepIso
    (X := (Action.res (FGModuleCat.{u} R) φ).obj (V.exteriorPower n))
    (Y := FDRep.exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n)
    (LinearEquiv.refl R (⋀[R]^n V)) fun g x ↦ by
      change (V.exteriorPower n).ρ (φ g) x =
        (exteriorPower ((Action.res (FGModuleCat.{u} R) φ).obj V) n).ρ g x
      rw [exteriorPower_ρ_apply, exteriorPower_ρ_apply]
      exact (rfl)

end CommRing

section Field

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- Dimension formula $\dim_k \bigl(\bigwedge_k^n V\bigr) = \binom{\dim_k V}{n}$. -/
@[simp]
theorem finrank_exteriorPower (V : FDRep k G) (n : ℕ) :
    Module.finrank k (V.exteriorPower n) = (Module.finrank k V).choose n :=
  _root_.exteriorPower.finrank_eq k V n

/-- Character of the $n$-th exterior power $\bigwedge_k^n V$ at $g \in G$ in terms of the
reversed characteristic polynomial of `V.ρ g`. -/
@[simp, grind =]
theorem character_exteriorPower_eq_sign_coeff_reverse_charpoly (V : FDRep k G) (n : ℕ) (g : G) :
    (V.exteriorPower n).character g = (-1 : k) ^ n * (V.ρ g).charpoly.reverse.coeff n := by
  rw [exteriorPower_def, FDRep.character_of, Representation.character,
    Representation.exteriorPower_apply, LinearMap.trace_exteriorPower_map]

end Field

end FDRep

namespace TauCeti

universe u v v'

section LambdaStructure

variable {k : Type u} {G : Type v} {H : Type v'} [Field k] [Monoid G] [Monoid H]

private def mkFDRepHom (X Y : FDRep k G) (f : X →ₗ[k] Y)
    (hf : ∀ (g : G) (x : X), f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y where
  hom := InducedCategory.homMk (ModuleCat.ofHom f)
  comm g := by apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; ext x; exact hf g x

private lemma fdrep_hom_ext {X Y : FDRep k G} {f₁ f₂ : X ⟶ Y}
    (h : ∀ x : X, f₁.hom.hom.hom x = f₂.hom.hom.hom x) : f₁ = f₂ := by
  apply Action.hom_ext; apply InducedCategory.hom_ext; apply ModuleCat.hom_ext
  exact LinearMap.ext h

private noncomputable def prodIsoBiprod (X Y : FDRep k G) :
    FDRep.of (Representation.prod X.ρ Y.ρ) ≅ X ⊞ Y :=
  let P : FDRep k G := FDRep.of (Representation.prod X.ρ Y.ρ)
  let fst : P ⟶ X := mkFDRepHom P X (LinearMap.fst k X Y) fun _ _ ↦ rfl
  let snd : P ⟶ Y := mkFDRepHom P Y (LinearMap.snd k X Y) fun _ _ ↦ rfl
  let inl : X ⟶ P := mkFDRepHom X P (LinearMap.inl k X Y) fun _ _ ↦ by simp [P]
  let inr : Y ⟶ P := mkFDRepHom Y P (LinearMap.inr k X Y) fun _ _ ↦ by simp [P]
  let b : BinaryBicone X Y :=
    { pt := P, fst := fst, snd := snd, inl := inl, inr := inr
      inl_fst := fdrep_hom_ext fun _ ↦ rfl, inl_snd := fdrep_hom_ext fun _ ↦ rfl
      inr_fst := fdrep_hom_ext fun _ ↦ rfl, inr_snd := fdrep_hom_ext fun _ ↦ rfl }
  biprod.uniqueUpToIso X Y <| isBinaryBilimitOfTotal b <| fdrep_hom_ext fun z ↦ by
    change (inl.hom.hom.hom (fst.hom.hom.hom z)) + (inr.hom.hom.hom (snd.hom.hom.hom z)) = z
    ext <;> [exact add_zero z.1; exact zero_add z.2]

private lemma directSum_toModule_lof_fin {m : ℕ} (M : Fin m → Type u)
    [∀ j, AddCommGroup (M j)] [∀ j, Module k (M j)] {N : Type u} [AddCommGroup N] [Module k N]
    {φ : ∀ j : Fin m, M j →ₗ[k] N} (i : Fin m) (y : M i) :
    DirectSum.toModule k (Fin m) N φ (DirectSum.lof k (Fin m) M i y) = φ i y :=
  DirectSum.toModule_lof k i y

private lemma splitK0_of_directSum :
    ∀ (m : ℕ) (F : Fin m → FDRep k G),
      (SplitK0.of (FDRep.of (Representation.directSum fun i ↦ (F i).ρ)) : repRing k G) =
        ∑ i : Fin m, SplitK0.of (F i)
  | 0, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact SplitK0.of_eq_zero_of_isZero
      ((IsZero.iff_id_eq_zero _).2 (fdrep_hom_ext fun _ ↦ Subsingleton.elim _ _))
  | m + 1, F => by
    let tail : FDRep k G := FDRep.of (Representation.directSum fun i : Fin m ↦ (F i.succ).ρ)
    let fwd : (⨁ i : Fin (m + 1), F i) →ₗ[k] (F 0 × tail) :=
      DirectSum.toModule k (Fin (m + 1)) (F 0 × tail) fun i ↦
        Fin.cases (LinearMap.inl k (F 0) tail)
          (fun j ↦ LinearMap.inr k (F 0) tail ∘ₗ
            DirectSum.lof k (Fin m) (fun j : Fin m ↦ F j.succ) j) i
    let bwd : (F 0 × tail) →ₗ[k] (⨁ i : Fin (m + 1), F i) :=
      (DirectSum.lof k (Fin (m + 1)) (fun i ↦ F i) 0).coprod
        (DirectSum.toModule k (Fin m) (⨁ i : Fin (m + 1), F i) fun j ↦
          DirectSum.lof k (Fin (m + 1)) (fun i ↦ F i) j.succ)
    have hfb : fwd ∘ₗ bwd = LinearMap.id := by
      refine LinearMap.prod_ext (LinearMap.ext fun x ↦ by simp [fwd, bwd])
        (DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun y ↦ ?_)
      change fwd (bwd (0, DirectSum.lof k (Fin m) (fun i : Fin m ↦ F i.succ) j y)) =
        (0, DirectSum.lof k (Fin m) (fun i : Fin m ↦ F i.succ) j y)
      dsimp only [bwd]
      rw [LinearMap.coprod_apply, map_zero, zero_add,
        directSum_toModule_lof_fin (fun j : Fin m ↦ F j.succ) j y]
      simp [fwd]
    have hbf : bwd ∘ₗ fwd = LinearMap.id :=
      DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun y ↦ by
        cases i using Fin.cases with
        | zero => simp [fwd, bwd]
        | succ j =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd]
          rw [directSum_toModule_lof_fin (fun i : Fin (m + 1) ↦ F i) j.succ y]
          simp only [Fin.cases_succ, LinearMap.comp_apply]
          change bwd (0, DirectSum.lof k (Fin m) (fun i : Fin m ↦ F i.succ) j y) = _
          dsimp only [bwd]
          rw [LinearMap.coprod_apply, map_zero, zero_add]
          exact directSum_toModule_lof_fin (fun i : Fin m ↦ F i.succ) j y
    let eLin : (⨁ i : Fin (m + 1), F i) ≃ₗ[k] (F 0 × tail) :=
      LinearEquiv.ofLinearMap fwd bwd hfb hbf
    have heq : ∀ (g : G) (z : ⨁ i : Fin (m + 1), F i),
        eLin ((Representation.directSum fun i : Fin (m + 1) ↦ (F i).ρ) g z) =
          (Representation.prod (F 0).ρ tail.ρ) g (eLin z) := fun g ↦ by
      suffices eLin.toLinearMap ∘ₗ (Representation.directSum fun i : Fin (m + 1) ↦ (F i).ρ) g =
          (Representation.prod (F 0).ρ tail.ρ) g ∘ₗ eLin.toLinearMap from
        fun z ↦ LinearMap.congr_fun this z
      refine DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun y ↦ ?_
      cases i using Fin.cases <;> simp [eLin, fwd, tail]
    have hIso : FDRep.of (Representation.directSum fun i : Fin (m + 1) ↦ (F i).ρ) ≅ F 0 ⊞ tail :=
      (eLin.toFDRepIso heq) ≪≫ prodIsoBiprod (F 0) tail
    rw [SplitK0.of_congr hIso, SplitK0.of_biprod, Fin.sum_univ_succ,
      splitK0_of_directSum m (fun j ↦ F j.succ)]

/-- Whitney sum identity in `TauCeti.repRing k G`:
$\bigl[\bigwedge_k^n (V \oplus W)\bigr] =
\sum_{i + j = n} \bigl[\bigwedge_k^i V\bigr] \cdot \bigl[\bigwedge_k^j W\bigr]$. -/
theorem repRing_exteriorPower_biprod (V W : FDRep k G) (n : ℕ) :
    (SplitK0.of ((V ⊞ W).exteriorPower n) : repRing k G) =
      ∑ p ∈ Finset.antidiagonal n,
        SplitK0.of (V.exteriorPower p.1) * SplitK0.of (W.exteriorPower p.2) := by
  let F : Fin (n + 1) → FDRep k G := fun i ↦ V.exteriorPower i ⊗ W.exteriorPower (n - i)
  have eProd : Representation.Equiv (V ⊞ W).ρ (Representation.prod V.ρ W.ρ) :=
    FDRep.isoToEquiv (prodIsoBiprod V W).symm
  have eExt : Representation.Equiv (Representation.directSum fun i : Fin (n + 1) ↦ (F i).ρ)
      ((V ⊞ W).exteriorPower n).ρ :=
    (Representation.exteriorPowerProdEquiv V.ρ W.ρ n).trans (eProd.symm.exteriorPower n)
  have hIso : FDRep.of (Representation.directSum fun i : Fin (n + 1) ↦ (F i).ρ) ≅
      (V ⊞ W).exteriorPower n :=
    eExt.toLinearEquiv.toFDRepIso fun g x ↦ LinearMap.congr_fun (eExt.isIntertwining' g) x
  rw [← SplitK0.of_congr hIso, splitK0_of_directSum (n + 1) F,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (SplitK0.of (V.exteriorPower i) : repRing k G) *
        SplitK0.of (W.exteriorPower j)) n,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ (SplitK0.of_mul_of _ _).symm

private lemma constantCoeff_exteriorSeriesObj (V : FDRep k G) :
    PowerSeries.constantCoeff
      (PowerSeries.mk fun n ↦ (SplitK0.of (V.exteriorPower n) : repRing k G)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
    SplitK0.of_congr V.exteriorPowerZeroIso, SplitK0.one_def]

variable (k G) in
/-- Total exterior-power generating series homomorphism $(R_k(G), +) \to R_k(G)[[t]]^\times$. -/
noncomputable def repRingLambdaLift :
    repRing k G →+ Additive (PowerSeries (repRing k G))ˣ :=
  SplitK0.lift
    { obj := fun V ↦ Additive.ofMul
        { val := PowerSeries.mk fun n ↦ SplitK0.of (V.exteriorPower n)
          inv := PowerSeries.invOfUnit
            (PowerSeries.mk fun n ↦ SplitK0.of (V.exteriorPower n)) 1
          val_inv := PowerSeries.mul_invOfUnit _ 1 (constantCoeff_exteriorSeriesObj V)
          inv_val := PowerSeries.invOfUnit_mul _ 1 (constantCoeff_exteriorSeriesObj V) }
      map_iso := fun V W e ↦ congrArg Additive.ofMul <| Units.ext <| PowerSeries.ext fun n ↦ by
        simp only [PowerSeries.coeff_mk]
        exact SplitK0.of_congr (FDRep.exteriorPowerMapIso e n)
      map_biprod := fun V W ↦ by
        rw [← ofMul_mul]
        refine congrArg Additive.ofMul <| Units.ext <| PowerSeries.ext fun n ↦ ?_
        simp only [Units.val_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
        exact repRing_exteriorPower_biprod V W n }

/-- Constant coefficient of the exterior-power generating series `repRingLambdaLift k G x` is
`1`. -/
@[simp]
theorem repRingLambdaLift_coeff_zero (x : repRing k G) :
    PowerSeries.coeff 0
      ((Additive.toMul (repRingLambdaLift k G x) : (PowerSeries (repRing k G))ˣ) :
        PowerSeries (repRing k G)) = 1 := by
  let cHom : Additive (PowerSeries (repRing k G))ˣ →+ Additive (repRing k G)ˣ :=
    AddMonoidHom.mk'
      (fun u ↦ Additive.ofMul
        (Units.map (PowerSeries.constantCoeff (R := repRing k G)).toMonoidHom
          (Additive.toMul u)))
      fun u₁ u₂ ↦ by simp [← ofMul_mul]
  have hzero : cHom.comp (repRingLambdaLift k G) = 0 := by
    refine SplitK0.hom_ext fun V ↦ ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, cHom, AddMonoidHom.mk'_apply,
      repRingLambdaLift, SplitK0.lift_of, toMul_ofMul, ← ofMul_one]
    exact congrArg Additive.ofMul (Units.ext (constantCoeff_exteriorSeriesObj V))
  have hx := congrArg (fun f : repRing k G →+ Additive (repRing k G)ˣ ↦
    ((Additive.toMul (f x) : (repRing k G)ˣ) : repRing k G)) hzero
  simpa [cHom, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hx

/-- Canonical `PreLambdaRing` structure on `TauCeti.repRing k G` with
$\lambda^n([V]) = \bigl[\bigwedge_k^n V\bigr]$. -/
noncomputable instance instPreLambdaRingRepRing : PreLambdaRing (repRing k G) where
  lambda n x := PowerSeries.coeff n
    ((Additive.toMul (repRingLambdaLift k G x) : (PowerSeries (repRing k G))ˣ) :
      PowerSeries (repRing k G))
  lambda_zero x := repRingLambdaLift_coeff_zero x
  lambda_one x := by
    let l1 : repRing k G →+ repRing k G :=
      { toFun y := PowerSeries.coeff 1
          ((Additive.toMul (repRingLambdaLift k G y) : (PowerSeries (repRing k G))ˣ) :
            PowerSeries (repRing k G))
        map_zero' := by simp [map_zero, PowerSeries.coeff_one]
        map_add' y₁ y₂ := by
          rw [map_add, toMul_add, Units.val_mul, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j ↦ PowerSeries.coeff i _ * PowerSeries.coeff j _) 1,
            Finset.sum_range_succ, Finset.sum_range_one]
          simp [add_comm] }
    have hl1 : l1 = AddMonoidHom.id (repRing k G) := by
      refine SplitK0.hom_ext fun V ↦ ?_
      simp only [l1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, repRingLambdaLift, SplitK0.lift_of,
        toMul_ofMul, PowerSeries.coeff_mk, AddMonoidHom.id_apply]
      exact SplitK0.of_congr V.exteriorPowerOneIso
    exact DFunLike.congr_fun hl1 x
  lambda_add n x y := by rw [map_add, toMul_add, Units.val_mul, PowerSeries.coeff_mul]

/-- On generator classes $[V] \in R_k(G)$, $\lambda^n([V]) = \bigl[\bigwedge_k^n V\bigr]$. -/
@[simp, grind =]
theorem repRing_lambda_of (V : FDRep k G) (n : ℕ) :
    PreLambdaRing.lambda n (SplitK0.of V : repRing k G) = SplitK0.of (V.exteriorPower n) := by
  change PowerSeries.coeff n
    ((Additive.toMul (repRingLambdaLift k G (SplitK0.of V)) : (PowerSeries (repRing k G))ˣ) :
      PowerSeries (repRing k G)) = SplitK0.of (V.exteriorPower n)
  simp [repRingLambdaLift]

/-- `TauCeti.instPreLambdaRingRepRing` is the unique `PreLambdaRing` structure on `repRing k G`
satisfying $\lambda^n([V]) = [\bigwedge_k^n V]$ on all objects $V \in \mathrm{FDRep}_k(G)$. -/
theorem repRing_preLambdaRing_unique (inst : PreLambdaRing (repRing k G))
    (h : ∀ (V : FDRep k G) (n : ℕ),
      @PreLambdaRing.lambda (repRing k G) _ inst n (SplitK0.of V) =
        SplitK0.of (V.exteriorPower n)) :
    inst = instPreLambdaRingRepRing := by
  have hhom : @PreLambdaRing.lambdaUnitsAddHom (repRing k G) _ inst =
      @PreLambdaRing.lambdaUnitsAddHom (repRing k G) _ instPreLambdaRingRepRing := by
    refine SplitK0.hom_ext fun V ↦ ?_
    simp only [@PreLambdaRing.lambdaUnitsAddHom_apply (repRing k G) _ inst,
      @PreLambdaRing.lambdaUnitsAddHom_apply (repRing k G) _ instPreLambdaRingRepRing]
    refine congrArg Additive.ofMul <| Units.ext <| PowerSeries.ext fun n ↦ ?_
    simp only [@PreLambdaRing.val_lambdaUnits (repRing k G) _ inst,
      @PreLambdaRing.val_lambdaUnits (repRing k G) _ instPreLambdaRingRepRing,
      @PreLambdaRing.coeff_lambdaSeries (repRing k G) _ inst,
      @PreLambdaRing.coeff_lambdaSeries (repRing k G) _ instPreLambdaRingRepRing,
      h V n, repRing_lambda_of V n]
  ext n x
  have hx := congrArg Additive.toMul (DFunLike.congr_fun hhom x)
  simp only [@PreLambdaRing.lambdaUnitsAddHom_apply (repRing k G) _ inst,
    @PreLambdaRing.lambdaUnitsAddHom_apply (repRing k G) _ instPreLambdaRingRepRing,
    toMul_ofMul] at hx
  have hc := congrArg (fun u : (PowerSeries (repRing k G))ˣ ↦
    PowerSeries.coeff n (u : PowerSeries (repRing k G))) hx
  simpa only [@PreLambdaRing.val_lambdaUnits (repRing k G) _ inst,
    @PreLambdaRing.val_lambdaUnits (repRing k G) _ instPreLambdaRingRepRing,
    @PreLambdaRing.coeff_lambdaSeries (repRing k G) _ inst,
    @PreLambdaRing.coeff_lambdaSeries (repRing k G) _ instPreLambdaRingRepRing] using hc

/-- Exterior powers above the dimension vanish in `TauCeti.repRing k G`. -/
theorem repRing_lambda_of_eq_zero_of_finrank_lt {V : FDRep k G} {n : ℕ}
    (h : Module.finrank k V < n) :
    PreLambdaRing.lambda n (SplitK0.of V : repRing k G) = 0 := by
  rw [repRing_lambda_of]
  refine SplitK0.of_eq_zero_of_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
  exact fdrep_hom_ext fun x ↦ _root_.exteriorPower.eq_zero_of_finrank_lt n h x

/-- The virtual dimension of $\lambda^n([V])$ in $R_k(G)$ equals $\binom{\dim_k V}{n}$. -/
@[grind =]
theorem repRingRank_lambda_of (V : FDRep k G) (n : ℕ) :
    repRingRank k G (PreLambdaRing.lambda n (SplitK0.of V)) =
      ((Module.finrank k V).choose n : ℤ) := by
  rw [repRing_lambda_of, repRingRank_of, FDRep.finrank_exteriorPower]

/-- Restriction `TauCeti.repRingRes` along $\varphi : G \to H$ commutes with $\lambda^n$. -/
@[simp, grind =]
theorem repRingRes_lambda (φ : G →* H) (n : ℕ) (y : repRing k H) :
    repRingRes k φ (PreLambdaRing.lambda n y) = PreLambdaRing.lambda n (repRingRes k φ y) := by
  let mapPS (u : (PowerSeries (repRing k H))ˣ) : (PowerSeries (repRing k G))ˣ :=
    { val := PowerSeries.map (repRingRes k φ) u.val
      inv := PowerSeries.map (repRingRes k φ) u.inv
      val_inv := by rw [← map_mul, u.val_inv, map_one]
      inv_val := by rw [← map_mul, u.inv_val, map_one] }
  let mapUnits : Additive (PowerSeries (repRing k H))ˣ →+ Additive (PowerSeries (repRing k G))ˣ :=
    AddMonoidHom.mk' (fun u ↦ Additive.ofMul (mapPS (Additive.toMul u))) fun u₁ u₂ ↦ by
      rw [← ofMul_mul]
      exact congrArg Additive.ofMul (Units.ext (map_mul (PowerSeries.map (repRingRes k φ)) _ _))
  have hhom : mapUnits.comp (PreLambdaRing.lambdaUnitsAddHom (repRing k H)) =
      (PreLambdaRing.lambdaUnitsAddHom (repRing k G)).comp (repRingRes k φ).toAddMonoidHom := by
    refine SplitK0.hom_ext fun V ↦ ?_
    simp only [AddMonoidHom.comp_apply, PreLambdaRing.lambdaUnitsAddHom_apply, mapUnits,
      AddMonoidHom.mk'_apply, toMul_ofMul, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, repRingRes_of]
    refine congrArg Additive.ofMul <| Units.ext <| PowerSeries.ext fun m ↦ ?_
    simp only [mapPS, PowerSeries.coeff_map, PreLambdaRing.val_lambdaUnits,
      PreLambdaRing.coeff_lambdaSeries, repRing_lambda_of, repRingRes_of]
    exact SplitK0.of_congr (FDRep.exteriorPowerActionResIso φ V m)
  have hy := congrArg Additive.toMul (DFunLike.congr_fun hhom y)
  simp only [AddMonoidHom.comp_apply, PreLambdaRing.lambdaUnitsAddHom_apply, mapUnits,
    AddMonoidHom.mk'_apply, toMul_ofMul, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass] at hy
  have hc := congrArg (fun u : (PowerSeries (repRing k G))ˣ ↦
    PowerSeries.coeff n (u : PowerSeries (repRing k G))) hy
  simpa only [mapPS, PowerSeries.coeff_map, PreLambdaRing.val_lambdaUnits,
    PreLambdaRing.coeff_lambdaSeries] using hc

/-- Restriction `TauCeti.repRingRes` along $\varphi : G \to H$ commutes with $\psi^n$. -/
@[simp, grind =]
theorem repRingRes_adamsOp (φ : G →* H) (n : ℕ) (y : repRing k H) :
    repRingRes k φ (PreLambdaRing.adamsOp n y) = PreLambdaRing.adamsOp n (repRingRes k φ y) :=
  PreLambdaRing.map_adamsOp_of_map_lambda (repRingRes k φ) (repRingRes_lambda φ) n y

private lemma repRingCharacter_adamsOp_of_apply (V : FDRep k G) {n : ℕ} (hn : 1 ≤ n) (g : G) :
    repRingCharacter k G (PreLambdaRing.adamsOp n (SplitK0.of V)) g = V.character (g ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let ev : repRing k G →+* k := (Pi.evalRingHom (fun _ : G ↦ k) g).comp (repRingCharacter k G)
    have hev_lambda : ∀ r : ℕ,
        ev ((-1 : repRing k G) ^ r * PreLambdaRing.lambda r (SplitK0.of V)) =
          (V.ρ g).charpoly.reverse.coeff r := fun r ↦ by
      simp only [ev, RingHom.comp_apply, Pi.evalRingHom_apply, map_mul, map_pow, map_neg, map_one,
        repRing_lambda_of, repRingCharacter_of,
        FDRep.character_exteriorPower_eq_sign_coeff_reverse_charpoly]
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hrec_adams := congrArg ev
      (PreLambdaRing.sum_signed_lambda_mul_adamsOp (r := m + 1) (by omega) (SplitK0.of V))
    simp only [map_sum, map_mul, map_neg, map_natCast, hev_lambda, Nat.add_sub_cancel] at hrec_adams
    have hrec_newton := LinearMap.mul_coeff_reverse_charpoly_eq_neg_sum (V.ρ g) (m + 1)
    have hpow_trace : ∀ j : ℕ, LinearMap.trace k V ((V.ρ g) ^ (j + 1)) =
        V.character (g ^ (j + 1)) := fun j ↦ by rw [← V.ρ.map_pow]; rfl
    simp_rw [hpow_trace, Nat.succ_sub_succ_eq_sub] at hrec_newton
    have hc0 : (V.ρ g).charpoly.reverse.coeff 0 = 1 := by
      have h0 := hev_lambda 0
      simp only [pow_zero, PreLambdaRing.lambda_zero, mul_one, map_one] at h0; exact h0.symm
    rw [Finset.sum_range_succ, Nat.sub_self, hc0, one_mul] at hrec_adams hrec_newton
    have hinit : ∑ j ∈ Finset.range m,
        (V.ρ g).charpoly.reverse.coeff (m - j) *
          ev (PreLambdaRing.adamsOp (j + 1) (SplitK0.of V)) =
        ∑ j ∈ Finset.range m,
          (V.ρ g).charpoly.reverse.coeff (m - j) * V.character (g ^ (j + 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt : j + 1 < m + 1 := by have := Finset.mem_range.mp hj; omega
        simp only [ev, RingHom.comp_apply, Pi.evalRingHom_apply, ih (j + 1) hlt (by omega)]
    rw [hinit] at hrec_adams
    have hgoal : ev (PreLambdaRing.adamsOp (m + 1) (SplitK0.of V)) =
        V.character (g ^ (m + 1)) := by linear_combination hrec_adams - hrec_newton
    simpa [ev] using hgoal

/-- Universal character formula $\chi_{k, G}(\psi^n(x))(g) = \chi_{k, G}(x)(g^n)$ for $n \ge 1$
over any field $k$ and monoid $G$. -/
@[simp, grind =]
theorem repRingCharacter_adamsOp_apply {n : ℕ} (hn : 1 ≤ n) (x : repRing k G) (g : G) :
    repRingCharacter k G (PreLambdaRing.adamsOp n x) g = repRingCharacter k G x (g ^ n) := by
  let lhsHom : repRing k G →+ k :=
    ((Pi.evalRingHom (fun _ : G ↦ k) g).toAddMonoidHom.comp
      (repRingCharacter k G).toAddMonoidHom).comp (PreLambdaRing.adamsAddHom n)
  let rhsHom : repRing k G →+ k :=
    (Pi.evalRingHom (fun _ : G ↦ k) (g ^ n)).toAddMonoidHom.comp
      (repRingCharacter k G).toAddMonoidHom
  have hEq : lhsHom = rhsHom := by
    refine SplitK0.hom_ext fun V ↦ ?_
    simp only [lhsHom, rhsHom, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Pi.evalRingHom_apply, PreLambdaRing.adamsAddHom_apply,
      repRingCharacter_adamsOp_of_apply V hn g, repRingCharacter_of]
  have hx := DFunLike.congr_fun hEq x
  simpa only [lhsHom, rhsHom, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, Pi.evalRingHom_apply, PreLambdaRing.adamsAddHom_apply] using hx

end LambdaStructure

section FiniteGroupAdams

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

/-- For a finite group $G$, $\chi_{k, G}(\psi^{|G|}(x))(g) = (\varepsilon_{k, G}(x) : k)$. -/
@[simp, grind =]
theorem repRingCharacter_adamsOp_natCard_apply (x : repRing k G) (g : G) :
    repRingCharacter k G (PreLambdaRing.adamsOp (Nat.card G) x) g =
      (repRingRank k G x : k) := by
  rw [repRingCharacter_adamsOp_apply Nat.card_pos, pow_card_eq_one', repRingCharacter_apply_one]

/-- For a finite group $G$ over a field $k$ of characteristic zero, `TauCeti.repRing k G` is an
Adams $\lambda$-ring. -/
instance instIsAdamsLambdaRingRepRing [CharZero k] : IsAdamsLambdaRing (repRing k G) where
  adamsOp_one_right hn := by
    apply repRingCharacter_injective; ext g; simp [repRingCharacter_adamsOp_apply hn]
  adamsOp_mul hn x y := by
    apply repRingCharacter_injective; ext g; simp [repRingCharacter_adamsOp_apply hn]
  adamsOp_comp {m n} hm hn x := by
    apply repRingCharacter_injective; ext g
    rw [repRingCharacter_adamsOp_apply hm, repRingCharacter_adamsOp_apply hn, ← pow_mul,
      ← repRingCharacter_adamsOp_apply (Nat.mul_pos hm hn)]

/-- Exponent law $\psi^{|G|}(x) = \varepsilon_{k, G}(x) \cdot 1$ in `TauCeti.repRing k G` for a
finite group $G$ in characteristic zero. -/
@[simp, grind =]
theorem repRing_adamsOp_natCard [CharZero k] (x : repRing k G) :
    PreLambdaRing.adamsOp (Nat.card G) x = (repRingRank k G x : repRing k G) := by
  apply repRingCharacter_injective; ext g
  rw [repRingCharacter_adamsOp_natCard_apply, map_intCast, Pi.intCast_apply]

/-- Exponent periodicity $\psi^{|G| + 1}(x) = x$ in `TauCeti.repRing k G` for a finite group $G$
in characteristic zero. -/
@[simp, grind =]
theorem repRing_adamsOp_natCard_add_one [CharZero k] (x : repRing k G) :
    PreLambdaRing.adamsOp (Nat.card G + 1) x = x := by
  apply repRingCharacter_injective; ext g
  rw [repRingCharacter_adamsOp_apply (Nat.succ_pos _), pow_succ, pow_card_eq_one', one_mul]

/-- Concrete nontrivial positive witness: the rational representation ring
$R_{\mathbb{Q}}(S_2)$ of `Equiv.Perm (Fin 2)` is a nontrivial Adams $\lambda$-ring. -/
theorem isAdamsLambdaRing_repRing_rat_perm_fin_two :
    Nontrivial (repRing ℚ (Equiv.Perm (Fin 2))) ∧
      IsAdamsLambdaRing (repRing ℚ (Equiv.Perm (Fin 2))) :=
  ⟨inferInstance, inferInstance⟩

end FiniteGroupAdams

end TauCeti

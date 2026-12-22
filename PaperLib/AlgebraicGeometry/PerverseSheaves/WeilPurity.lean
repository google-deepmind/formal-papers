module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.FrobeniusWeight
public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity.Pullback
public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import PaperLib.RingTheory.Smooth.RelativeDimension
public import Mathlib.Algebra.Ring.PUnit
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Algebra.Field.ZMod

/-!
# Geometric Frobenius and Deligne's Weil II Purity Theorem

Building on `WeilPurity.Cohomology` (module structure, coefficient extensions, and degree-`0`
identification of pro-étale $\ell$-adic cohomology) and `WeilPurity.Pullback` (contravariant
pro-étale pullback functoriality), this module constructs geometric base change and geometric
$q$-power Frobenius endomorphisms over finite fields, states the unified Deligne Weil II
compactly supported $\ell$-adic cohomology theorem (`megatheorem`), derives Deligne's upper and
lower weight bounds as well as their purity and orthogonality consequences
(`@[megatheorem_corollary]`), and establishes (under standard Lean axioms) base-case witnesses and
sharpness counterexamples.

## Main definitions

* `AlgebraicGeometry.geometricBaseChange`, `AlgebraicGeometry.geometricBaseChangeMap`:
  geometric base change $X_{\bar{k}} = X \times_{\mathrm{Spec}\,k} \mathrm{Spec}\,\bar{k}$ and its
  functorial action on $k$-morphisms.
* `AlgebraicGeometry.geometricFrobenius`, `AlgebraicGeometry.geometricFrobeniusEnd`:
  the geometric $q$-power Frobenius endomorphism on $X_{\bar{k}}$ and its induced endomorphism on
  $H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)$.
* `AlgebraicGeometry.emptyToSpec`, `AlgebraicGeometry.geometricBaseChangeSpecFieldIso`:
  canonical empty and point scheme witnesses over `Spec (.of k)`.

## Main results

* `AlgebraicGeometry.geometricFrobenius_naturality`,
  `AlgebraicGeometry.ellAdicCohomologyAlgClosedPullback_comm_geometricFrobeniusEnd`:
  naturality of geometric Frobenius and intertwining with cohomological pullback.
* `PaperLib.AlgebraicGeometry.PerverseSheaves.deligne_weil_ii_compact_support_cohomology`:
  unified Deligne Weil II, Grothendieck–Lefschetz trace formula, proper comparison, and smooth
  Poincaré duality theorem on compactly supported $\ell$-adic cohomology for separated finite-type
  schemes over finite fields (`megatheorem`).
* `AlgebraicGeometry.deligne_weil_ii_proper_weights_le`,
  `AlgebraicGeometry.deligne_weil_ii_smooth_weights_ge`:
  Deligne's Weil II upper weight bound for proper schemes and lower weight bound for smooth,
  separated, quasi-compact schemes over finite fields (`@[megatheorem_corollary]`).
* `AlgebraicGeometry.deligne_weil_purity_smooth_proper`,
  `AlgebraicGeometry.eq_zero_of_intertwine_ellAdicCohomology_ne_degree`,
  `AlgebraicGeometry.eq_zero_of_intertwine_smooth_to_proper_of_lt`,
  `AlgebraicGeometry.ellAdicCohomology_weight_unique`,
  `AlgebraicGeometry.isIotaPunctuallyPure_tateTwist_ellAdicCohomology`,
  `AlgebraicGeometry.isIotaPunctuallyPure_geometricFrobeniusEnd_pow`:
  smooth proper purity, weight-orthogonality vanishing, weight uniqueness, Tate-twist shifts, and
  Frobenius-power purity (`@[megatheorem_corollary]`).
* `PaperLib.AlgebraicGeometry.PerverseSheaves.deligne_weil_ii_compact_support_base_case_empty`,
  `AlgebraicGeometry.deligne_weil_purity_base_case_empty`,
  `AlgebraicGeometry.finrank_ellAdicCohomologyAlgClosed_zero_spec_field`,
  `AlgebraicGeometry.deligne_weil_purity_base_case_spec_field_zero`,
  `AlgebraicGeometry.weight_drop_sharpness_nodal_operator`,
  `AlgebraicGeometry.weight_elevation_sharpness_torus_operator`:
  base-case witnesses and smoothness/properness sharpness counterexamples proved under standard
  Lean axioms.

## Implementation notes

## References

* P. Deligne (1980), *La conjecture de Weil : II*, Publ. Math. IHÉS 52, 137–252,
  DOI `10.1007/BF02684780` (Théorème 3.3.1, Corollaire 3.3.4, Corollaire 3.3.5, Corollaire 3.3.9).
* M. Artin, A. Grothendieck, and J.-L. Verdier (1973), *Théorie des topos et cohomologie étale des
  schémas* (SGA 4, Tome 3), Lecture Notes in Math. 305, Springer-Verlag, Berlin,
  DOI `10.1007/BFb0070714`, MR `0354654`, zbMATH `0245.00002` (Exposé X, Corollaire 4.3;
  Exposé XIV, Corollaire 3.2; Exposé XVII; Exposé XVIII, Théorème 3.2.5).
* A. Grothendieck (1977), *Cohomologie $\ell$-adique et fonctions $L$* (SGA 5), Lecture Notes in
  Math. 589, Springer-Verlag, Berlin, ISBN `978-3-540-08248-4` (Exposés III & XII).
* P. Deligne (1977), *Cohomologie étale* (SGA 4½), Lecture Notes in Math. 569, Springer-Verlag,
  Berlin, DOI `10.1007/BFb0091516` (`[Th. finitude]`, Théorème 1.1; Rapport, Théorème 3.2).
* R. Kiehl and R. Weissauer (2001), *Weil Conjectures, Perverse Sheaves and l'adic Fourier
  Transform*, Ergeb. Math. Grenzgeb. (3) 42, Springer-Verlag, Berlin,
  DOI `10.1007/978-3-662-04576-3` (Chapter II).
* B. Bhatt and P. Scholze (2015), *The pro-étale topology for schemes*, Astérisque 369, 99–201,
  ISBN `978-2-85629-805-3`.
-/

public section

universe u

open CategoryTheory Limits Opposite

/-! ### Geometric base change and geometric $q$-power Frobenius -/

namespace AlgebraicGeometry

section GeometricFrobenius

/-- Geometric base change $X_{\bar{k}} = X \times_{\mathrm{Spec}\, k} \mathrm{Spec}\,\bar{k}$ of a
`k`-scheme `a : X ⟶ Spec (.of k)` to `AlgebraicClosure k`. -/
@[expose] noncomputable def geometricBaseChange {k : Type u} [Field k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) : Scheme.{u} :=
  Limits.pullback a (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))

/-- Definitional expansion of `AlgebraicGeometry.geometricBaseChange`. -/
theorem geometricBaseChange_def {k : Type u} [Field k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) :
    geometricBaseChange a =
      Limits.pullback a (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) := rfl

/-- Base change of a `k`-morphism `f : X ⟶ Y` (`f ≫ b = a`) to `AlgebraicClosure k`. -/
@[expose] noncomputable def geometricBaseChangeMap {k : Type u} [Field k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)} (f : X ⟶ Y) (hf : f ≫ b = a) :
    geometricBaseChange a ⟶ geometricBaseChange b :=
  Limits.pullback.map a _ b _ f (𝟙 _) (𝟙 _) (by simpa using hf.symm) (by simp)

/-- Definitional expansion of `AlgebraicGeometry.geometricBaseChangeMap`. -/
theorem geometricBaseChangeMap_def {k : Type u} [Field k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)} (f : X ⟶ Y) (hf : f ≫ b = a) :
    geometricBaseChangeMap f hf =
      Limits.pullback.map a _ b _ f (𝟙 _) (𝟙 _) (by simpa using hf.symm) (by simp) := rfl

/-- Geometric base change sends the identity morphism `𝟙 X` to `𝟙 (geometricBaseChange a)`. -/
@[simp]
theorem geometricBaseChangeMap_id {k : Type u} [Field k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) :
    geometricBaseChangeMap (𝟙 X) (Category.id_comp a) = 𝟙 (geometricBaseChange a) := by
  dsimp only [geometricBaseChange, geometricBaseChangeMap]
  apply pullback.hom_ext <;> simp

/-- Functoriality of geometric base change under composition of `k`-morphisms. -/
theorem geometricBaseChangeMap_comp {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)} {c : Z ⟶ Spec (.of k)}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f ≫ b = a) (hg : g ≫ c = b) :
    geometricBaseChangeMap (f ≫ g) (by rw [Category.assoc, hg, hf]) =
      geometricBaseChangeMap f hf ≫ geometricBaseChangeMap g hg := by
  dsimp only [geometricBaseChange, geometricBaseChangeMap]
  apply pullback.hom_ext <;> simp

/-- Base change preserves isomorphisms over `Spec (.of k)`. -/
instance isIso_geometricBaseChangeMap {k : Type u} [Field k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)} (f : X ⟶ Y) (hf : f ≫ b = a) [IsIso f] :
    IsIso (geometricBaseChangeMap f hf) := by
  have hinv : inv f ≫ a = b := by rw [← hf, IsIso.inv_hom_id_assoc]
  refine ⟨⟨geometricBaseChangeMap (inv f) hinv, ?_, ?_⟩⟩
  · rw [← geometricBaseChangeMap_comp]
    convert geometricBaseChangeMap_id a
    exact IsIso.hom_inv_id f
  · rw [← geometricBaseChangeMap_comp]
    convert geometricBaseChangeMap_id b
    exact IsIso.inv_hom_id f

private lemma finiteField_exists_prime_pow (k : Type u) [Field k] [Finite k] :
    ∃ e : ℕ, (ringChar k).Prime ∧ Nat.card k = ringChar k ^ e := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨n, hp, hcard⟩ := FiniteField.card k (ringChar k)
  exact ⟨n, hp, by simpa [Nat.card_eq_fintype_card] using hcard⟩

/-- Geometric $q$-power Frobenius endomorphism
$\mathrm{Frob}_{X/k} = F_{X, q} \times_{\mathrm{Spec}\,k} \mathrm{id}_{\mathrm{Spec}\,\bar{k}}$
on `geometricBaseChange a` over a finite field `k`. -/
noncomputable def geometricFrobenius {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) : geometricBaseChange a ⟶ geometricBaseChange a :=
  let e := (finiteField_exists_prime_pow k).choose
  let hspec := (finiteField_exists_prime_pow k).choose_spec
  have : Fact (ringChar k).Prime := ⟨hspec.1⟩
  geometricBaseChangeMap (Scheme.qPowerFrobenius k a e hspec.2)
    (Scheme.qPowerFrobenius_over k a e hspec.2)

/-- Geometric Frobenius commutes with base change of any `k`-morphism `f : X ⟶ Y`. -/
theorem geometricFrobenius_naturality {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)} (f : X ⟶ Y) (hf : f ≫ b = a) :
    geometricFrobenius a ≫ geometricBaseChangeMap f hf =
      geometricBaseChangeMap f hf ≫ geometricFrobenius b := by
  let e := (finiteField_exists_prime_pow k).choose
  have hspec := (finiteField_exists_prime_pow k).choose_spec
  have : Fact (ringChar k).Prime := ⟨hspec.1⟩
  change geometricBaseChangeMap (Scheme.qPowerFrobenius k a e hspec.2)
        (Scheme.qPowerFrobenius_over k a e hspec.2) ≫ geometricBaseChangeMap f hf =
      geometricBaseChangeMap f hf ≫ geometricBaseChangeMap (Scheme.qPowerFrobenius k b e hspec.2)
        (Scheme.qPowerFrobenius_over k b e hspec.2)
  rw [← geometricBaseChangeMap_comp, ← geometricBaseChangeMap_comp]
  have hnat := Scheme.qPowerFrobenius_naturality k a b f e hspec.2
  dsimp only [geometricBaseChange, geometricBaseChangeMap]
  apply pullback.hom_ext <;> simp [hnat]

/-- On `Spec (.of k)` itself, the geometric $q$-power Frobenius is the identity morphism. -/
@[simp]
theorem geometricFrobenius_spec_field {k : Type u} [Field k] [Finite k] :
    geometricFrobenius (𝟙 (Spec (.of k))) = 𝟙 (geometricBaseChange (𝟙 (Spec (.of k)))) := by
  let e := (finiteField_exists_prime_pow k).choose
  have hspec := (finiteField_exists_prime_pow k).choose_spec
  have : Fact (ringChar k).Prime := ⟨hspec.1⟩
  have hq : Scheme.qPowerFrobenius k (𝟙 (Spec (.of k))) e hspec.2 = 𝟙 (Spec (.of k)) := by
    rw [Scheme.qPowerFrobenius_eq_iterated]
    exact Scheme.iterateFrobenius_spec_eq_id k e hspec.2
  change geometricBaseChangeMap (Scheme.qPowerFrobenius k (𝟙 (Spec (.of k))) e hspec.2)
      (Scheme.qPowerFrobenius_over k (𝟙 (Spec (.of k))) e hspec.2) = _
  dsimp only [geometricBaseChange, geometricBaseChangeMap]
  apply pullback.hom_ext <;> simp [hq]

/-- The induced geometric Frobenius endomorphism on algebraically closed $\ell$-adic cohomology
$H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)$. -/
noncomputable def geometricFrobeniusEnd {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Module.End (AlgebraicClosure ℚ_[ℓ]) ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) :=
  (geometricFrobenius a).ellAdicCohomologyAlgClosedPullback ℓ n

/-- Definitional expansion of `AlgebraicGeometry.geometricFrobeniusEnd`. -/
theorem geometricFrobeniusEnd_def {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    geometricFrobeniusEnd a ℓ n =
      (geometricFrobenius a).ellAdicCohomologyAlgClosedPullback ℓ n := (rfl)

/-- Pullback along the geometric base change of any `k`-morphism intertwines the geometric
Frobenius endomorphisms on algebraically closed $\ell$-adic cohomology. -/
theorem ellAdicCohomologyAlgClosedPullback_comm_geometricFrobeniusEnd
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)} (f : X ⟶ Y) (hf : f ≫ b = a)
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n).comp
        (geometricFrobeniusEnd b ℓ n) =
      (geometricFrobeniusEnd a ℓ n).comp
        ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) := by
  rw [geometricFrobeniusEnd_def, geometricFrobeniusEnd_def,
    ← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp,
    ← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp,
    geometricFrobenius_naturality]

end GeometricFrobenius

end AlgebraicGeometry

/-! ### Unified compactly supported $\ell$-adic cohomology (`megatheorem`) -/

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

open _root_.AlgebraicGeometry

/-- **Compactly Supported $\ell$-adic Cohomology, Deligne's Weil II Weight Theorem,
Grothendieck–Lefschetz Trace Formula, and Smooth Poincaré Duality**:
* *Deligne's Weil II upper weight bound on $H^n_c$*: P. Deligne, *La conjecture de Weil : II*,
  Publ. Math. IHÉS 52 (1980), 137–252, DOI `10.1007/BF02684780`, Théorème 3.3.1, Corollaire 3.3.4,
  Corollaire 3.3.5, and Corollaire 3.3.9.
* *Cohomology with compact supports, finiteness, cohomological dimension vanishing, and
  Frobenius-equivariant Poincaré duality*: M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie
  des topos et cohomologie étale des schémas* (SGA 4), Tome 3, Lecture Notes in Math. 305,
  Springer-Verlag, Berlin, 1973, Exposé X, Corollaire 4.3; Exposé XIV, Corollaire 3.2;
  Exposé XVII; and Exposé XVIII, Théorème 3.2.5, DOI `10.1007/BFb0070714`, MR `0354654`,
  zbMATH `0245.00002`; P. Deligne, *Cohomologie étale* (SGA 4½), Lecture Notes in Math. 569,
  Springer-Verlag, Berlin, 1977, `[Th. finitude]`, Théorème 1.1, DOI `10.1007/BFb0091516`.
* *Grothendieck–Lefschetz trace formula*: A. Grothendieck, *Cohomologie $\ell$-adique et
  fonctions $L$* (SGA 5), Lecture Notes in Math. 589, Springer-Verlag, Berlin, 1977, Exposés III &
  XII, ISBN `978-3-540-08248-4`; P. Deligne, SGA 4½, Rapport, Théorème 3.2; R. Kiehl and
  R. Weissauer, *Weil Conjectures, Perverse Sheaves and l'adic Fourier Transform*, Ergeb. Math.
  Grenzgeb. (3) 42, Springer-Verlag, Berlin, 2001, Chapter II, DOI `10.1007/978-3-662-04576-3`.
* *Pro-étale comparison*: B. Bhatt and P. Scholze, *The pro-étale topology for schemes*,
  Astérisque 369 (2015), 99–201, ISBN `978-2-85629-805-3`.

For any separated finite-type scheme `a : X ⟶ Spec (.of k)` over a finite field `k` and prime `ℓ`
invertible in `k`, there exist finite-dimensional compactly supported $\ell$-adic cohomology spaces
`Hc n` equipped with geometric Frobenius endomorphisms `Fc n` and a cohomological dimension bound
`N` such that:
1. `Hc n = 0` for `n > N` and the Grothendieck–Lefschetz trace formula holds for all `m ≥ 1`;
2. `Fc n` has $\iota$-punctual Frobenius weights `≤ n` for every embedding
   `ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ` and every `n`;
3. if `IsProper a`, then $H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell) \simeq H^n_c$
   Frobenius-equivariantly for all `n`;
4. if `Smooth a`, then $H^n$ and $H^n_c$ decompose Frobenius-equivariantly over equidimensional
   clopen components of dimensions `0 ≤ d ≤ D`, each vanishing above degree `2 * d`, admitting a
   nondegenerate Tate-twisted `|k|^d`-Frobenius-equivariant Poincaré duality pairing between degree
   `i` of `H^*` and degree `2 * d - i` of `H^*_c`, and supported exclusively in dimension `d₀`
   whenever `SmoothOfRelativeDimension d₀ a`. -/
megatheorem deligne_weil_ii_compact_support_cohomology
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsSeparated a] [QuasiCompact a] [LocallyOfFiniteType a]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∃ (Hc : ℕ → Type) (_ : ∀ n, AddCommGroup (Hc n))
      (_ : ∀ n, Module (AlgebraicClosure ℚ_[ℓ]) (Hc n))
      (_ : ∀ n, FiniteDimensional (AlgebraicClosure ℚ_[ℓ]) (Hc n))
      (Fc : ∀ n, Module.End (AlgebraicClosure ℚ_[ℓ]) (Hc n))
      (N : ℕ),
      ((∀ n, N < n → Subsingleton (Hc n)) ∧
       (∀ m : ℕ, 1 ≤ m →
         (a.extensionPointCount m : AlgebraicClosure ℚ_[ℓ]) =
           ∑ i : Fin (N + 1),
             (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.val *
               LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) (Hc i.val) ((Fc i.val) ^ m))) ∧
      (∀ (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ),
        Module.End.HasIotaWeightsLE ι (Nat.card k) 1 (n : ℤ) (Fc n)) ∧
      (IsProper a → ∀ n : ℕ,
        ∃ e : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
            Hc n,
          e.toLinearMap.comp (geometricFrobeniusEnd a ℓ n) = (Fc n).comp e.toLinearMap) ∧
      (Smooth a →
        ∃ (D : ℕ)
          (Vc Wc : Fin (D + 1) → ℕ → Type)
          (_ : ∀ d n, AddCommGroup (Vc d n))
          (_ : ∀ d n, Module (AlgebraicClosure ℚ_[ℓ]) (Vc d n))
          (_ : ∀ d n, FiniteDimensional (AlgebraicClosure ℚ_[ℓ]) (Vc d n))
          (_ : ∀ d n, AddCommGroup (Wc d n))
          (_ : ∀ d n, Module (AlgebraicClosure ℚ_[ℓ]) (Wc d n))
          (_ : ∀ d n, FiniteDimensional (AlgebraicClosure ℚ_[ℓ]) (Wc d n))
          (FV : ∀ d n, Module.End (AlgebraicClosure ℚ_[ℓ]) (Vc d n))
          (FW : ∀ d n, Module.End (AlgebraicClosure ℚ_[ℓ]) (Wc d n)),
          (∀ n : ℕ,
            (∃ e : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[
                AlgebraicClosure ℚ_[ℓ]] (∀ d : Fin (D + 1), Vc d n),
              ∀ x d, e (geometricFrobeniusEnd a ℓ n x) d = FV d n (e x d)) ∧
            (∃ e : Hc n ≃ₗ[AlgebraicClosure ℚ_[ℓ]] (∀ d : Fin (D + 1), Wc d n),
              ∀ x d, e (Fc n x) d = FW d n (e x d))) ∧
          (∀ (d : Fin (D + 1)) (n : ℕ),
            2 * d.val < n → Subsingleton (Vc d n) ∧ Subsingleton (Wc d n)) ∧
          (∀ (d : Fin (D + 1)) (i : Fin (2 * d.val + 1)),
            ∃ B : Vc d i.val →ₗ[AlgebraicClosure ℚ_[ℓ]]
                Wc d (2 * d.val - i.val) →ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ],
              Function.Bijective B ∧
              ∀ x y, B (FV d i.val x) (FW d (2 * d.val - i.val) y) =
                (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ d.val * B x y) ∧
          (∀ d₀ : ℕ, SmoothOfRelativeDimension d₀ a →
            ∀ (d : Fin (D + 1)) (n : ℕ), d.val ≠ d₀ →
              Subsingleton (Vc d n) ∧ Subsingleton (Wc d n)))

end PaperLib.AlgebraicGeometry.PerverseSheaves

namespace AlgebraicGeometry

/-! ### Deligne's Weil II weight bounds (`@[megatheorem_corollary]`) -/

section WeilIICorollariesFromCompactSupport

/-- **Deligne's Weil II upper weight bound for proper schemes** (deduced from
`PaperLib.AlgebraicGeometry.PerverseSheaves.deligne_weil_ii_compact_support_cohomology`):
for a proper `k`-scheme `a` over a finite field `k` and prime `ℓ` invertible in `k`,
$H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)$ is finite-dimensional with $\iota$-punctual
Frobenius weights `≤ n`. -/
@[megatheorem_corollary]
theorem deligne_weil_ii_proper_weights_le
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsProper a] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) ∧
    Module.End.HasIotaWeightsLE ι (Nat.card k) 1 (n : ℤ)
      (geometricFrobeniusEnd a ℓ n) := by
  obtain ⟨Hc, _, _, hfin, Fc, _, _, hle, hprop, _⟩ :=
    PaperLib.AlgebraicGeometry.PerverseSheaves.deligne_weil_ii_compact_support_cohomology
      a ℓ hℓ
  obtain ⟨e, he⟩ := hprop inferInstance n
  have := hfin n
  refine ⟨e.symm.finiteDimensional, ?_⟩
  exact (Module.End.hasIotaWeightsLE_iff_of_linearEquiv e ι (Nat.card k) 1 (n : ℤ) he).mpr
    (hle ι n)

private lemma hasEigenvalue_of_equivariant_pairing
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {FV : Module.End K V} {FW : Module.End K W}
    {B : V →ₗ[K] W →ₗ[K] K} (hB : Function.Bijective B)
    {c : K} (hc : c ≠ 0) (hpair : ∀ x y, B (FV x) (FW y) = c * B x y)
    {α : K} (hα : Module.End.HasEigenvalue FV α) :
    α ≠ 0 ∧ Module.End.HasEigenvalue FW (c * α⁻¹) := by
  obtain ⟨x, hx_mem, hx_ne⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
  rw [Module.End.mem_eigenspace_iff] at hx_mem
  have hα_ne : α ≠ 0 := by
    intro h0
    have hBx : B x = 0 := by
      ext y
      have h := hpair x y
      rw [hx_mem, h0, zero_smul, map_zero, LinearMap.zero_apply] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hc
    exact hx_ne (hB.1 (hBx.trans (map_zero B).symm))
  refine ⟨hα_ne, ?_⟩
  let g : W →ₗ[K] W := FW - (c * α⁻¹) • LinearMap.id
  have hBx_ann : ∀ y : W, B x (g y) = 0 := by
    intro y
    have h1 := hpair x y
    rw [hx_mem, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have h2 : B x (FW y) = c * α⁻¹ * B x y := by
      have hmul := congrArg (α⁻¹ * ·) h1
      rw [← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul] at hmul
      rw [hmul]; ring
    simp [g, h2]
  have hnot_surj : ¬ Function.Surjective g := by
    intro hsurj
    have hBx : B x = 0 := by
      ext z
      obtain ⟨y, rfl⟩ := hsurj z
      exact hBx_ann y
    exact hx_ne (hB.1 (hBx.trans (map_zero B).symm))
  have hnot_inj : ¬ Function.Injective g :=
    fun hinj ↦ hnot_surj (LinearMap.injective_iff_surjective.mp hinj)
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨y, hy0, hy_ne⟩ := hnot_inj
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨y, ?_, hy_ne⟩
  rw [Module.End.mem_eigenspace_iff]
  exact sub_eq_zero.mp (by simpa [g] using hy0)

/-- **Deligne's Weil II lower weight bound for smooth separated quasi-compact schemes** (deduced
from `PaperLib.AlgebraicGeometry.PerverseSheaves.deligne_weil_ii_compact_support_cohomology`):
for a smooth, separated, quasi-compact `k`-scheme `a` over a finite field `k` and prime `ℓ`
invertible in `k`, $H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)$ is finite-dimensional with
$\iota$-punctual Frobenius weights `≥ n`. -/
@[megatheorem_corollary]
theorem deligne_weil_ii_smooth_weights_ge
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [Smooth a] [IsSeparated a] [QuasiCompact a] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) ∧
    Module.End.HasIotaWeightsGE ι (Nat.card k) 1 (n : ℤ)
      (geometricFrobeniusEnd a ℓ n) := by
  let K := AlgebraicClosure ℚ_[ℓ]
  obtain ⟨Hc, _, _, _, Fc, _, _, hle, _, hsm⟩ :=
    PaperLib.AlgebraicGeometry.PerverseSheaves.deligne_weil_ii_compact_support_cohomology
      a ℓ hℓ
  obtain ⟨D, Vc, Wc, _, _, hfinV, _, _, hfinW, FV, FW, hdecomp, hvan, hpair, _⟩ :=
    hsm inferInstance
  obtain ⟨⟨eV, heV⟩, _⟩ := hdecomp n
  have hfin_pi : FiniteDimensional K (∀ d : Fin (D + 1), Vc d n) := by
    have := fun d ↦ hfinV d n
    exact Module.Finite.pi
  refine ⟨eV.symm.finiteDimensional, fun α hα ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hev_ne : eV v ≠ 0 := fun h ↦ hv_ne (eV.injective (h.trans (map_zero eV).symm))
  have ⟨d, hd_ne⟩ : ∃ d : Fin (D + 1), eV v d ≠ 0 := by
    by_contra h
    push Not at h
    exact hev_ne (funext h)
  have hα_d : Module.End.HasEigenvalue (FV d n) α := by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨eV v d, ?_, hd_ne⟩
    rw [Module.End.mem_eigenspace_iff, ← heV v d, hv_mem, map_smul, Pi.smul_apply]
  have hn_le : n ≤ 2 * d.val := by
    by_contra hgt
    have := (hvan d n (by omega)).1
    exact hd_ne (Subsingleton.elim _ _)
  let i : Fin (2 * d.val + 1) := ⟨n, by omega⟩
  obtain ⟨B, hB_bij, hB_eq⟩ := hpair d i
  have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast Finite.card_pos (α := k)
  have hq_ne_K : ((Nat.card k : K) ^ d.val) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finite.card_pos (α := k)).ne')
  have := hfinW d (2 * d.val - n)
  obtain ⟨hα_ne, hβ_eig⟩ :=
    hasEigenvalue_of_equivariant_pairing hB_bij hq_ne_K hB_eq hα_d
  obtain ⟨_, ⟨eW, heW⟩⟩ := hdecomp (2 * d.val - n)
  have hβ_Fc : Module.End.HasEigenvalue (Fc (2 * d.val - n))
      ((Nat.card k : K) ^ d.val * α⁻¹) := by
    obtain ⟨y, hy_mem, hy_ne⟩ :=
      (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hβ_eig)
    rw [Module.End.mem_eigenspace_iff] at hy_mem
    let u : ∀ d' : Fin (D + 1), Wc d' (2 * d.val - n) :=
      fun d' ↦ if h : d' = d then h ▸ y else 0
    have hu_ne : u ≠ 0 := fun h ↦ hy_ne (by simpa [u] using congrFun h d)
    have hinv_ne : eW.symm u ≠ 0 :=
      fun h ↦ hu_ne (eW.symm.injective (h.trans (map_zero eW.symm).symm))
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨eW.symm u, ?_, hinv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    apply eW.injective
    ext d'
    rw [heW, eW.apply_symm_apply, map_smul, eW.apply_symm_apply, Pi.smul_apply]
    by_cases hd' : d' = d
    · subst hd'; simpa [u] using hy_mem
    · simp [u, hd']
  have hbound := hle ι (2 * d.val - n) _ hβ_Fc
  have hnorm_β :
      ‖ι ((Nat.card k : K) ^ d.val * α⁻¹)‖ = (Nat.card k : ℝ) ^ d.val / ‖ι α‖ := by
    rw [map_mul, map_pow, map_natCast, map_inv₀, norm_mul, norm_pow,
      Complex.norm_natCast, norm_inv, div_eq_mul_inv]
  rw [hnorm_β] at hbound
  have hnorm_pos : 0 < ‖ι α‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hα_ne)
  have hmul : (Nat.card k : ℝ) ^ d.val ≤
      (Nat.card k : ℝ) ^ (((1 : ℕ) : ℝ) * (((2 * d.val - n : ℕ) : ℤ) : ℝ) / 2) * ‖ι α‖ :=
    (div_le_iff₀ hnorm_pos).mp hbound
  have hexp :
      (Nat.card k : ℝ) ^ (((1 : ℕ) : ℝ) * ((n : ℤ) : ℝ) / 2) *
        (Nat.card k : ℝ) ^ (((1 : ℕ) : ℝ) * (((2 * d.val - n : ℕ) : ℤ) : ℝ) / 2) =
      (Nat.card k : ℝ) ^ d.val := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast]
    congr 1
    have hsub : ((2 * d.val - n : ℕ) : ℝ) = 2 * (d.val : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub hn_le, Nat.cast_mul, Nat.cast_ofNat]
    push_cast
    rw [hsub]
    ring
  have hpos_rpow :
      0 < (Nat.card k : ℝ) ^ (((1 : ℕ) : ℝ) * (((2 * d.val - n : ℕ) : ℤ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos hq_pos _
  rw [← hexp] at hmul
  exact le_of_mul_le_mul_right (by simpa [mul_comm] using hmul) hpos_rpow

end WeilIICorollariesFromCompactSupport

/-! ### Deligne Weil purity and weight-orthogonality corollaries -/

section WeilPurityCorollaries

private lemma one_lt_natCard_of_field (k : Type u) [Field k] [Finite k] : 1 < Nat.card k :=
  Finite.one_lt_card

/-- **Deligne's Weil purity for smooth proper schemes**:
$H^n(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)$ is finite-dimensional and
`geometricFrobeniusEnd a ℓ n` is $\iota$-punctually pure of weight `n`. -/
@[megatheorem_corollary]
theorem deligne_weil_purity_smooth_proper
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsProper a] [Smooth a] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) ∧
    Module.End.IsIotaPunctuallyPure ι (Nat.card k) 1 (n : ℤ)
      (geometricFrobeniusEnd a ℓ n) := by
  have hle := deligne_weil_ii_proper_weights_le a ℓ hℓ ι n
  have hge := deligne_weil_ii_smooth_weights_ge a ℓ hℓ ι n
  exact ⟨hle.1, (Module.End.isIotaPunctuallyPure_iff_le_and_ge _ _ _ _ _).mpr ⟨hle.2, hge.2⟩⟩

/-- **Degree-separated Frobenius orthogonality for smooth proper schemes**: for smooth proper
`k`-schemes `a`, `b` and `n₁ ≠ n₂`, every Frobenius-intertwining linear map from degree `n₁` to
degree `n₂` vanishes. -/
@[megatheorem_corollary]
theorem eq_zero_of_intertwine_ellAdicCohomology_ne_degree
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
    [IsProper a] [Smooth a] [IsProper b] [Smooth b]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ)
    {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    (φ : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n₁ →ₗ[AlgebraicClosure ℚ_[ℓ]]
      (geometricBaseChange b).EllAdicCohomologyAlgClosed ℓ n₂)
    (hφ : φ.comp (geometricFrobeniusEnd a ℓ n₁) = (geometricFrobeniusEnd b ℓ n₂).comp φ) :
    φ = 0 := by
  obtain ⟨hfin, hp₁⟩ := deligne_weil_purity_smooth_proper a ℓ hℓ ι n₁
  obtain ⟨_, hp₂⟩ := deligne_weil_purity_smooth_proper b ℓ hℓ ι n₂
  exact Module.End.eq_zero_of_isIotaPunctuallyPure_of_ne (one_lt_natCard_of_field k) le_rfl
    (by exact_mod_cast hne) hp₁ hp₂ hφ

/-- **Smooth-to-proper weight orthogonality**: for smooth separated quasi-compact `a` and proper
`b` with `n₂ < n₁`, every Frobenius-intertwining linear map from degree `n₁` to degree `n₂`
vanishes. -/
@[megatheorem_corollary]
theorem eq_zero_of_intertwine_smooth_to_proper_of_lt
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
    [Smooth a] [IsSeparated a] [QuasiCompact a] [IsProper b]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ)
    {n₁ n₂ : ℕ} (hlt : n₂ < n₁)
    (φ : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n₁ →ₗ[AlgebraicClosure ℚ_[ℓ]]
      (geometricBaseChange b).EllAdicCohomologyAlgClosed ℓ n₂)
    (hφ : φ.comp (geometricFrobeniusEnd a ℓ n₁) = (geometricFrobeniusEnd b ℓ n₂).comp φ) :
    φ = 0 := by
  obtain ⟨hfin, hge⟩ := deligne_weil_ii_smooth_weights_ge a ℓ hℓ ι n₁
  obtain ⟨_, hle⟩ := deligne_weil_ii_proper_weights_le b ℓ hℓ ι n₂
  exact Module.End.eq_zero_of_hasIotaWeightsGE_of_hasIotaWeightsLE_of_lt
    (one_lt_natCard_of_field k) le_rfl (by exact_mod_cast hlt) hge hle hφ

/-- **Uniqueness of pure weight on nontrivial cohomology**: on nontrivial smooth proper cohomology
in degree `n`, any $\iota$-punctual pure weight `w` equals `n`. -/
@[megatheorem_corollary]
theorem ellAdicCohomology_weight_unique
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsProper a] [Smooth a] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ)
    [Nontrivial ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n)] {w : ℤ}
    (hw : Module.End.IsIotaPunctuallyPure ι (Nat.card k) 1 w (geometricFrobeniusEnd a ℓ n)) :
    w = (n : ℤ) := by
  obtain ⟨hfin, hp⟩ := deligne_weil_purity_smooth_proper a ℓ hℓ ι n
  exact Module.End.IsIotaPunctuallyPure.weight_unique (one_lt_natCard_of_field k) le_rfl
    (Module.End.exists_eigenvalue (geometricFrobeniusEnd a ℓ n)) hw hp

/-- **Tate-twist weight shift on smooth proper cohomology**: rescaling `geometricFrobeniusEnd a ℓ n`
by `((Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ (-r))` shifts weight to `n - 2 * r`. -/
@[megatheorem_corollary]
theorem isIotaPunctuallyPure_tateTwist_ellAdicCohomology
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsProper a] [Smooth a] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) (r : ℤ) :
    Module.End.IsIotaPunctuallyPure ι (Nat.card k) 1 ((n : ℤ) - 2 * r)
      (((Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ (-r)) • geometricFrobeniusEnd a ℓ n) := by
  obtain ⟨_, hp⟩ := deligne_weil_purity_smooth_proper a ℓ hℓ ι n
  have h1 : 1 ≤ Nat.card k := (one_lt_natCard_of_field k).le
  have hq : ι (Nat.card k : AlgebraicClosure ℚ_[ℓ]) = (Nat.card k : ℂ) := map_natCast ι _
  simpa using (Module.End.isIotaPunctuallyPure_zpow_smul_iff (d := 1) h1 hq (n : ℤ) r
    (geometricFrobeniusEnd a ℓ n)).mpr hp

/-- **Frobenius-power purity on smooth proper cohomology**: for `1 ≤ m`,
`(geometricFrobeniusEnd a ℓ n) ^ m` is $\iota$-punctually pure of weight `n` at degree `m`. -/
@[megatheorem_corollary]
theorem isIotaPunctuallyPure_geometricFrobeniusEnd_pow
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsProper a] [Smooth a] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Module.End.IsIotaPunctuallyPure ι (Nat.card k) m (n : ℤ)
      ((geometricFrobeniusEnd a ℓ n) ^ m) := by
  obtain ⟨_, hp⟩ := deligne_weil_purity_smooth_proper a ℓ hℓ ι n
  simpa using (Module.End.isIotaPunctuallyPure_pow_iff (ι := ι) (q := Nat.card k) (d := 1) hm
    (n : ℤ) (geometricFrobeniusEnd a ℓ n)).mpr hp

end WeilPurityCorollaries

/-! ### Base-case (under standard Lean axioms) witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

/-- Canonical structure morphism from the empty affine scheme `Spec (.of PUnit)` to
`Spec (.of k)`. -/
@[expose] noncomputable def emptyToSpec (k : Type u) [CommRing k] :
    Spec (.of PUnit.{u + 1}) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom
    { toFun _ := PUnit.unit
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl })

/-- Definitional expansion of `AlgebraicGeometry.emptyToSpec`. -/
theorem emptyToSpec_def (k : Type u) [CommRing k] :
    emptyToSpec k = Spec.map (CommRingCat.ofHom
      { toFun := fun _ ↦ PUnit.unit
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }) := rfl

/-- **Base Case 1 (empty scheme, all degrees; standard Lean axioms)**: over any finite field `k`,
`emptyToSpec k` has finite-dimensional (zero) $\ell$-adic cohomology in every degree `n`, with
geometric Frobenius unconditionally $\iota$-punctually pure of weight `n`. -/
theorem deligne_weil_purity_base_case_empty
    {k : Type u} [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n) ∧
    Module.End.IsIotaPunctuallyPure ι (Nat.card k) 1 (n : ℤ)
      (geometricFrobeniusEnd (emptyToSpec k) ℓ n) := by
  have hempty_punit : IsEmpty (Spec (.of PUnit.{u + 1})) :=
    ⟨fun x ↦ x.asIdeal.ne_top_iff_one.mp x.isPrime.ne_top
      (Subsingleton.elim (1 : PUnit.{u + 1}) 0 ▸ x.asIdeal.zero_mem)⟩
  have hempty : IsEmpty (geometricBaseChange (emptyToSpec k)) :=
    ⟨fun x ↦ hempty_punit.false
      ((pullback.fst (emptyToSpec k)
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) x)⟩
  have : Subsingleton ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n) :=
    Scheme.instSubsingletonEllAdicCohomologyAlgClosedOfIsEmpty _ _ _
  refine ⟨⟨⟨∅, by ext v; simp [Subsingleton.elim v 0]⟩⟩, fun α hα ↦ ?_⟩
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
  obtain ⟨v, _, hv⟩ := hα
  exact absurd (Subsingleton.elim v 0) hv

/-- Canonical isomorphism
`geometricBaseChange (𝟙 (Spec (.of k))) ≅ Spec (.of (AlgebraicClosure k))`. -/
noncomputable def geometricBaseChangeSpecFieldIso (k : Type u) [Field k] :
    geometricBaseChange (𝟙 (Spec (.of k))) ≅ Spec (.of (AlgebraicClosure k)) where
  hom := pullback.snd (𝟙 (Spec (.of k)))
    (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  inv := pullback.lift
    (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    (𝟙 (Spec (.of (AlgebraicClosure k)))) (by simp)
  hom_inv_id := by
    dsimp only [geometricBaseChange]
    apply pullback.hom_ext
    · simp [← pullback.condition]
    · simp
  inv_hom_id := by
    dsimp only [geometricBaseChange]
    simp

/-- **Nontrivial dimension witness (standard Lean axioms)**: for any field `k` and prime `ℓ`, the
degree-`0` algebraically closed $\ell$-adic cohomology of
`geometricBaseChange (𝟙 (Spec (.of k)))` has `finrank = 1`. -/
theorem finrank_ellAdicCohomologyAlgClosed_zero_spec_field (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) = 1 := by
  let e := (Scheme.ellAdicCohomologyAlgClosedIsoOfIso
    (geometricBaseChangeSpecFieldIso k) ℓ 0).symm.trans
    (Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv (AlgebraicClosure k) ℓ)
  rw [e.finrank_eq, Module.finrank_self]

/-- **Base Case 2 (`Spec (.of k)` in degree `0`, nontrivial 1-dimensional witness; standard Lean
axioms)**: over any finite field `k`, $H^0(\mathrm{Spec}\,\bar{k}, \overline{\mathbb{Q}}_\ell)$ is
1-dimensional and the geometric Frobenius is unconditionally $\iota$-punctually pure of weight
`0`. -/
theorem deligne_weil_purity_base_case_spec_field_zero
    {k : Type u} [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) :
    FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) ∧
    Module.End.IsIotaPunctuallyPure ι (Nat.card k) 1 0
      (geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ 0) := by
  let e := (Scheme.ellAdicCohomologyAlgClosedIsoOfIso
    (geometricBaseChangeSpecFieldIso k) ℓ 0).symm.trans
    (Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv (AlgebraicClosure k) ℓ)
  refine ⟨e.symm.finiteDimensional, fun α hα ↦ ?_⟩
  rw [geometricFrobeniusEnd_def, geometricFrobenius_spec_field,
    Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id] at hα
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
  rw [Module.End.mem_eigenspace_iff, LinearMap.id_apply] at hv_mem
  have hsub : (1 - α) • v = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hv_mem
  have hα1 : α = 1 := (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)).symm
  simp [hα1]

private lemma hasEigenvalue_smul_id_iff {E : Type*} [Field E] (c α : E) :
    Module.End.HasEigenvalue (c • (LinearMap.id : E →ₗ[E] E)) α ↔ α = c := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv_mem, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      smul_eq_mul] at hv_mem
    exact (mul_right_cancel₀ hv_ne hv_mem).symm
  · rintro rfl
    exact ⟨1, by rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, LinearMap.id_apply],
      one_ne_zero⟩

/-- **Sharpness counterexample 1 (weight drop — nodal curve)**: for `1 < q` and `ι : E →+* ℂ`,
`LinearMap.id : E →ₗ[E] E` satisfies `HasIotaWeightsLE ι q 1 1` while violating
`HasIotaWeightsGE ι q 1 1` and `IsIotaPunctuallyPure ι q 1 1`. -/
theorem weight_drop_sharpness_nodal_operator {E : Type*} [Field E] (ι : E →+* ℂ)
    {q : ℕ} (hq : 1 < q) :
    Module.End.HasIotaWeightsLE ι q 1 1 (LinearMap.id : E →ₗ[E] E) ∧
    ¬ Module.End.HasIotaWeightsGE ι q 1 1 (LinearMap.id : E →ₗ[E] E) ∧
    ¬ Module.End.IsIotaPunctuallyPure ι q 1 1 (LinearMap.id : E →ₗ[E] E) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hlt : (1 : ℝ) < (q : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℤ) : ℝ) / 2) := by
    simpa using Real.one_lt_rpow hq' (show (0 : ℝ) < 1 / 2 by positivity)
  have heig1 : Module.End.HasEigenvalue (LinearMap.id : E →ₗ[E] E) 1 := by
    simpa using (hasEigenvalue_smul_id_iff (1 : E) 1).mpr rfl
  refine ⟨fun α hα ↦ ?_, fun hge ↦ ?_, fun hp ↦ ?_⟩
  · rw [(hasEigenvalue_smul_id_iff (1 : E) α).mp (by simpa using hα), map_one, norm_one]
    exact hlt.le
  · have h := hge 1 heig1; rw [map_one, norm_one] at h; exact not_lt_of_ge h hlt
  · have h := hp 1 heig1; rw [map_one, norm_one] at h; exact hlt.ne h

/-- **Sharpness counterexample 2 (weight elevation — multiplicative torus $\mathbb{G}_m$)**: for
`1 < q` and `ι : E →+* ℂ`, `(q : E) • LinearMap.id : E →ₗ[E] E` satisfies `HasIotaWeightsGE ι q 1 1`
while violating `HasIotaWeightsLE ι q 1 1` and `IsIotaPunctuallyPure ι q 1 1`. -/
theorem weight_elevation_sharpness_torus_operator {E : Type*} [Field E] (ι : E →+* ℂ)
    {q : ℕ} (hq : 1 < q) :
    Module.End.HasIotaWeightsGE ι q 1 1 ((q : E) • (LinearMap.id : E →ₗ[E] E)) ∧
    ¬ Module.End.HasIotaWeightsLE ι q 1 1 ((q : E) • (LinearMap.id : E →ₗ[E] E)) ∧
    ¬ Module.End.IsIotaPunctuallyPure ι q 1 1 ((q : E) • (LinearMap.id : E →ₗ[E] E)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hlt : (q : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℤ) : ℝ) / 2) < (q : ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hq' (show ((1 : ℕ) : ℝ) * ((1 : ℤ) : ℝ) / 2 < 1 by
      norm_num)
  have hnorm : ‖ι (q : E)‖ = (q : ℝ) := by rw [map_natCast, Complex.norm_natCast]
  have heigq : Module.End.HasEigenvalue ((q : E) • (LinearMap.id : E →ₗ[E] E)) (q : E) :=
    (hasEigenvalue_smul_id_iff (q : E) (q : E)).mpr rfl
  refine ⟨fun α hα ↦ ?_, fun hle ↦ ?_, fun hp ↦ ?_⟩
  · rw [(hasEigenvalue_smul_id_iff (q : E) α).mp hα, hnorm]; exact hlt.le
  · have h := hle (q : E) heigq; rw [hnorm] at h; exact not_lt_of_ge h hlt
  · have h := hp (q : E) heigq; rw [hnorm] at h; exact hlt.ne' h

end WitnessesAndSharpness

end AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

open _root_.AlgebraicGeometry

/-- **Unconditional base case (empty scheme, standard Lean axioms)**: `emptyToSpec k` satisfies
every clause of `deligne_weil_ii_compact_support_cohomology` with `Hc n = PUnit` and `N = 0`. -/
theorem deligne_weil_ii_compact_support_base_case_empty
    {k : Type u} [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (Hc : ℕ → Type) (_ : ∀ n, AddCommGroup (Hc n))
      (_ : ∀ n, Module (AlgebraicClosure ℚ_[ℓ]) (Hc n))
      (_ : ∀ n, FiniteDimensional (AlgebraicClosure ℚ_[ℓ]) (Hc n))
      (Fc : ∀ n, Module.End (AlgebraicClosure ℚ_[ℓ]) (Hc n))
      (N : ℕ),
      ((∀ n, N < n → Subsingleton (Hc n)) ∧
       (∀ m : ℕ, 1 ≤ m →
         ((emptyToSpec k).extensionPointCount m : AlgebraicClosure ℚ_[ℓ]) =
           ∑ i : Fin (N + 1),
             (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.val *
               LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) (Hc i.val) ((Fc i.val) ^ m))) ∧
      (∀ (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ),
        Module.End.HasIotaWeightsLE ι (Nat.card k) 1 (n : ℤ) (Fc n)) ∧
      (IsProper (emptyToSpec k) → ∀ n : ℕ,
        ∃ e : (geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[
            AlgebraicClosure ℚ_[ℓ]] Hc n,
          e.toLinearMap.comp (geometricFrobeniusEnd (emptyToSpec k) ℓ n) =
            (Fc n).comp e.toLinearMap) ∧
      (Smooth (emptyToSpec k) →
        ∃ (D : ℕ)
          (Vc Wc : Fin (D + 1) → ℕ → Type)
          (_ : ∀ d n, AddCommGroup (Vc d n))
          (_ : ∀ d n, Module (AlgebraicClosure ℚ_[ℓ]) (Vc d n))
          (_ : ∀ d n, FiniteDimensional (AlgebraicClosure ℚ_[ℓ]) (Vc d n))
          (_ : ∀ d n, AddCommGroup (Wc d n))
          (_ : ∀ d n, Module (AlgebraicClosure ℚ_[ℓ]) (Wc d n))
          (_ : ∀ d n, FiniteDimensional (AlgebraicClosure ℚ_[ℓ]) (Wc d n))
          (FV : ∀ d n, Module.End (AlgebraicClosure ℚ_[ℓ]) (Vc d n))
          (FW : ∀ d n, Module.End (AlgebraicClosure ℚ_[ℓ]) (Wc d n)),
          (∀ n : ℕ,
            (∃ e : (geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[
                AlgebraicClosure ℚ_[ℓ]] (∀ d : Fin (D + 1), Vc d n),
              ∀ x d, e (geometricFrobeniusEnd (emptyToSpec k) ℓ n x) d = FV d n (e x d)) ∧
            (∃ e : Hc n ≃ₗ[AlgebraicClosure ℚ_[ℓ]] (∀ d : Fin (D + 1), Wc d n),
              ∀ x d, e (Fc n x) d = FW d n (e x d))) ∧
          (∀ (d : Fin (D + 1)) (n : ℕ),
            2 * d.val < n → Subsingleton (Vc d n) ∧ Subsingleton (Wc d n)) ∧
          (∀ (d : Fin (D + 1)) (i : Fin (2 * d.val + 1)),
            ∃ B : Vc d i.val →ₗ[AlgebraicClosure ℚ_[ℓ]]
                Wc d (2 * d.val - i.val) →ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ],
              Function.Bijective B ∧
              ∀ x y, B (FV d i.val x) (FW d (2 * d.val - i.val) y) =
                (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ d.val * B x y) ∧
          (∀ d₀ : ℕ, SmoothOfRelativeDimension d₀ (emptyToSpec k) →
            ∀ (d : Fin (D + 1)) (n : ℕ), d.val ≠ d₀ →
              Subsingleton (Vc d n) ∧ Subsingleton (Wc d n))) := by
  let K := AlgebraicClosure ℚ_[ℓ]
  have hempty_punit : IsEmpty (Spec (.of PUnit.{u + 1})) :=
    ⟨fun x ↦ x.asIdeal.ne_top_iff_one.mp x.isPrime.ne_top
      (Subsingleton.elim (1 : PUnit.{u + 1}) 0 ▸ x.asIdeal.zero_mem)⟩
  have : IsEmpty (geometricBaseChange (emptyToSpec k)) :=
    ⟨fun x ↦ hempty_punit.false ((pullback.fst (emptyToSpec k) _) x)⟩
  have hsub (n : ℕ) :
      Subsingleton ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n) :=
    Scheme.instSubsingletonEllAdicCohomologyAlgClosedOfIsEmpty _ _ _
  refine ⟨fun _ ↦ PUnit, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ 0, 0, ⟨fun _ _ ↦ inferInstance, ?_⟩, ?_, ?_, ?_⟩
  · intro m hm
    rw [show (emptyToSpec k).extensionPointCount m = 0 from by
          let : CharP k (ringChar k) := ringChar.charP k
          let : NeZero m := ⟨by omega⟩
          rw [(emptyToSpec k).extensionPointCount_of_neZero m, ← Scheme.Hom.natCard_rationalPoint]
          have : IsEmpty ((emptyToSpec k).RationalPoint
              (ULift.{u} (FiniteField.Extension k (ringChar k) m))) :=
            ⟨fun p ↦ hempty_punit.false (p.val (IsLocalRing.closedPoint _))⟩
          exact Nat.card_of_isEmpty, Nat.cast_zero, Fin.sum_univ_one]
    simp [zero_pow (show m ≠ 0 by omega)]
  · intro ι n α hα
    obtain ⟨v, _, hv⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
    exact absurd (Subsingleton.elim v 0) hv
  · intro _ n
    have := hsub n
    let e : (geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[K] PUnit :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _ }
    exact ⟨e, by ext x⟩
  · intro _
    refine ⟨0, fun _ _ ↦ PUnit, fun _ _ ↦ PUnit,
      fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance,
      fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance,
      fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, fun _ _ _ ↦ ⟨inferInstance, inferInstance⟩, ?_,
      fun _ _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩⟩
    · intro n
      have := hsub n
      let e₁ : (geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[K]
          (Fin 1 → PUnit) :=
        { toFun := fun _ _ ↦ PUnit.unit
          invFun := fun _ ↦ 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      let e₂ : PUnit ≃ₗ[K] (Fin 1 → PUnit) :=
        { toFun := fun _ _ ↦ PUnit.unit
          invFun := fun _ ↦ PUnit.unit
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      exact ⟨⟨e₁, fun _ _ ↦ rfl⟩, ⟨e₂, fun _ _ ↦ rfl⟩⟩
    · intro d i
      refine ⟨0, ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun f ↦ ⟨PUnit.unit, ?_⟩⟩, fun _ _ ↦ by simp⟩
      ext y
      change (0 : K) = f y
      have hy : y = 0 := Subsingleton.elim y 0
      rw [hy, map_zero]

-- Non-degenerate universe-polymorphic joint-hypothesis witness for
-- `deligne_weil_ii_compact_support_cohomology` (under standard Lean axioms): the étale double cover
-- `Spec (k × k) ⟶ Spec k` over `k = ULift.{u} (ZMod 2)` at `ℓ = 3`.
private example :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (X : Scheme.{u})
      (a : X ⟶ Spec (.of k)) (_ : IsSeparated a) (_ : QuasiCompact a) (_ : LocallyOfFiniteType a)
      (ℓ : ℕ) (_ : Fact ℓ.Prime),
      Nonempty X ∧ Nontrivial X ∧ (ℓ : k) ≠ 0 := by
  let k := ULift.{u} (ZMod 2)
  let a : Spec (.of (k × k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))
  have hfin : IsFinite a :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hprop : IsProper a := inferInstance
  have hprime : Fact (3 : ℕ).Prime := ⟨by decide⟩
  have h3ne : ((3 : ℕ) : k) ≠ 0 := fun h ↦ absurd (congrArg ULift.down h) (by decide)
  have hp1 : (RingHom.ker (RingHom.fst k k)).IsPrime := RingHom.ker_isPrime (RingHom.fst k k)
  have hp2 : (RingHom.ker (RingHom.snd k k)).IsPrime := RingHom.ker_isPrime (RingHom.snd k k)
  have hne : (⟨RingHom.ker (RingHom.fst k k), hp1⟩ : PrimeSpectrum (k × k)) ≠
      ⟨RingHom.ker (RingHom.snd k k), hp2⟩ := by
    intro h
    have hmem : ((0 : k), (1 : k)) ∈ RingHom.ker (RingHom.snd k k) := by
      have : RingHom.ker (RingHom.fst k k) = RingHom.ker (RingHom.snd k k) :=
        congrArg PrimeSpectrum.asIdeal h
      rw [← this]
      simp [RingHom.mem_ker]
    simp [RingHom.mem_ker] at hmem
  exact ⟨k, inferInstance, inferInstance, Spec (.of (k × k)), a,
    inferInstance, inferInstance, inferInstance, 3, hprime,
    ⟨⟨RingHom.ker (RingHom.fst k k), hp1⟩⟩, ⟨_, _, hne⟩, h3ne⟩

end PaperLib.AlgebraicGeometry.PerverseSheaves

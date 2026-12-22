module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.RepresentationTheory.Quiver.StackVolume
public import PaperLib.RepresentationTheory.Quiver.RepresentationSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RepresentationTheory.Quiver.EulerForm

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quiver Representation Nullcones, Arrow Socles, and Counting Polynomials

This module develops the representation-theoretic and enumerative foundations for the nullcone of
quiver representations:

1. **Nilpotent Quiver Representations and the Arrow Socle**:
   Defines `TauCeti.RepSpace.IsNilpotent`, establishes its defining equations, zero and acyclic
   cases, and gauge-group invariance (`isNilpotent_smul_gauge`), and defines the simultaneous arrow
   kernel `TauCeti.RepSpace.arrowSocle` with its membership and path annihilation API.
2. **Semigroup Levitzki Theorem and Non-Vanishing of the Arrow Socle**:
   Proves `Module.End.exists_ne_zero_forall_apply_eq_zero_of_isNilpotent` and deduces
   `TauCeti.RepSpace.arrowSocle_ne_bot_of_isNilpotent`.
3. **Ordered Dimension Decompositions and the Nullcone Exponent**:
   Defines `Quiver.OrderedDimDecomp`, `Quiver.orderedDimDecomps_ne_zero_eq`, and
   `Quiver.nullconeExponent`, and identifies `Quiver.nullconeExponent` via `TauCeti.eulerForm`.
4. **Explicit Nullcone Counting Polynomial**:
   Proves `Quiver.qBinom_alternating_sum` and `Quiver.qBinom_mul_qBinom_comm`, defines
   `Quiver.nullconeCountingPoly`, and proves `Quiver.nullconeCountingPoly_recurrence`.
5. **Finite-Field Point Counting and Euler-Twisted Inverse Identity**:
   Proves `Quiver.card_nilpotentRepSpace_eq_eval_nullconeCountingPoly` and the Euler-twisted
   inverse identity `Quiver.nullconeCountingPoly_twisted_inverse` in `LaurentSeries ℚ`.
6. **Concrete Witnesses**:
   Provides explicit `[Nontrivial]` witnesses on `TauCeti.Quiver.OneLoop` and
   `TauCeti.Quiver.Kronecker Bool`.

## Main declarations

- `TauCeti.RepSpace.IsNilpotent`, `TauCeti.RepSpace.isNilpotent_def`,
  `TauCeti.RepSpace.isNilpotent_iff`, `TauCeti.RepSpace.isNilpotent_zero`,
  `TauCeti.RepSpace.isNilpotent_smul_gauge`, `TauCeti.RepSpace.isNilpotent_of_isAcyclic`,
  `TauCeti.RepSpace.arrowSocle`, `TauCeti.RepSpace.arrowSocle_def`,
  `TauCeti.RepSpace.mem_arrowSocle_iff`, `TauCeti.RepSpace.evalPath_eq_zero_of_mem_arrowSocle`.
- `Module.End.exists_ne_zero_forall_apply_eq_zero_of_isNilpotent`,
  `TauCeti.RepSpace.arrowSocle_ne_bot_of_isNilpotent`.
- `Quiver.OrderedDimDecomp`,
  `Quiver.orderedDimDecomps_ne_zero_eq`, `Quiver.nullconeExponent`, `Quiver.nullconeExponent_nil`,
  `Quiver.nullconeExponent_cons`, `Quiver.nullconeExponent_append_singleton`,
  `Quiver.nullconeExponent_eq_intCast`.
- `Quiver.qBinom_alternating_sum`, `Quiver.qBinom_mul_qBinom_comm`, `Quiver.nullconeSummand`,
  `Quiver.nullconeCountingPoly`, `Quiver.nullconeCountingPoly_eq_sum_orderedDimDecomps`,
  `Quiver.nullconeCountingPoly_zero`, `Quiver.nullconeCountingPoly_recurrence`.
- `Quiver.card_nilpotentRepSpace_eq_eval_nullconeCountingPoly`,
  `Quiver.gaugeGroupLaurentSeries`, `Quiver.nullconeLaurentSeries`,
  `Quiver.nullconeCountingPoly_twisted_inverse`.
- `Quiver.oneLoopNilpotentWitness`, `Quiver.isNilpotent_oneLoopNilpotentWitness`,
  `Quiver.not_isNilpotent_oneLoopIdWitness`, `Quiver.nullconeCountingPoly_oneLoop_two`,
  `Quiver.card_nilpotentRepSpace_oneLoop_zmod2`, `Quiver.isNilpotent_kroneckerBoolPencilPoint`.

## Source correspondence

- Standard theory of quiver representation nullcones and finite-field point counts:
  L. Le Bruyn (2001), *Optimal filtrations on representations of finite-dimensional algebras*,
  Trans. Amer. Math. Soc. **353**, 411--426; T. Bozec, O. Schiffmann, and E. Vasserot (2020),
  Ann. Sci. Éc. Norm. Supér. **53**, 1501--1544; L. Gösmann and M. Reineke (2026),
  *Motives of nullcones of quiver representations*, SIGMA **22**, 020.

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

/-! ### Nilpotent quiver representations and the arrow socle -/

namespace TauCeti.RepSpace

universe u v w t

section GeneralRing

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- A representation `x : RepSpace k Q V` is **nilpotent** if every closed path `p : i ⟶* i` of
positive length evaluates to a nilpotent $k$-linear endomorphism `x.evalPath p`. -/
def IsNilpotent (x : RepSpace k Q V) : Prop :=
  ∀ (i : Q) (p : _root_.Quiver.Path i i), 0 < p.length → _root_.IsNilpotent (x.evalPath p)

/-- Unfolding equation for `TauCeti.RepSpace.IsNilpotent`. -/
theorem isNilpotent_def (x : RepSpace k Q V) :
    x.IsNilpotent =
      ∀ (i : Q) (p : _root_.Quiver.Path i i), 0 < p.length → _root_.IsNilpotent (x.evalPath p) :=
  rfl

/-- Characterization of `TauCeti.RepSpace.IsNilpotent` via positive-length closed paths. -/
theorem isNilpotent_iff (x : RepSpace k Q V) :
    x.IsNilpotent ↔
      ∀ (i : Q) (p : _root_.Quiver.Path i i), 0 < p.length → _root_.IsNilpotent (x.evalPath p) :=
  Iff.rfl

/-- The zero representation `0 : RepSpace k Q V` is nilpotent. -/
@[simp]
theorem isNilpotent_zero : (0 : RepSpace k Q V).IsNilpotent := by
  intro i p hp; rcases p with _ | ⟨q, a⟩
  · exact absurd hp (Nat.lt_irrefl 0)
  · rw [evalPath_cons, zero_apply, LinearMap.zero_comp]; exact _root_.IsNilpotent.zero

private lemma linearEquiv_conj_pow {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (f : M →ₗ[R] M) (n : ℕ) :
    (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) ^ n =
      e.toLinearMap.comp ((f ^ n).comp e.symm.toLinearMap) := by
  induction n with
  | zero => ext v; simp
  | succ n ih =>
    rw [pow_succ, pow_succ]; change ((e.toLinearMap.comp (f.comp e.symm.toLinearMap)) ^ n).comp
      (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) =
      e.toLinearMap.comp (((f ^ n).comp f).comp e.symm.toLinearMap); rw [ih]; ext v; simp

private lemma isNilpotent_conj_linearEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (f : M →ₗ[R] M) :
    _root_.IsNilpotent (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) ↔ _root_.IsNilpotent f := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · rw [linearEquiv_conj_pow] at hn; ext v
    exact e.injective ((show e ((f ^ n) v) = 0 by
      simpa using LinearMap.congr_fun hn (e v)).trans (map_zero e).symm)
  · rw [linearEquiv_conj_pow, hn, LinearMap.zero_comp, LinearMap.comp_zero]

/-- **Gauge-Group Invariance of Nilpotency**: `g • x` is nilpotent if and only if `x` is
nilpotent. -/
@[simp, grind =]
theorem isNilpotent_smul_gauge (g : GaugeGroup k V) (x : RepSpace k Q V) :
    (g • x).IsNilpotent ↔ x.IsNilpotent :=
  forall₂_congr fun i p ↦ imp_congr_right fun _ ↦ by
    rw [evalPath_smul]; exact isNilpotent_conj_linearEquiv (g i) (x.evalPath p)

/-- Every representation of an acyclic quiver is nilpotent. -/
theorem isNilpotent_of_isAcyclic (hQ : Quiver.IsAcyclic Q) (x : RepSpace k Q V) :
    x.IsNilpotent := fun _ p hp ↦ by
  have hnil := hQ.eq_nil p; subst hnil; exact absurd hp (Nat.lt_irrefl 0)

/-- The **arrow socle** of `x : RepSpace k Q V`: the submodule of vertex-vector tuples
`v : ∀ i : Q, V i` annihilated by every arrow evaluation `x i j a`. -/
def arrowSocle (x : RepSpace k Q V) : Submodule k (∀ i : Q, V i) where
  carrier := { v | ∀ (i j : Q) (a : i ⟶ j), x i j a (v i) = 0 }
  zero_mem' i j a := by simp
  add_mem' {u v} hu hv i j a := by simp [hu i j a, hv i j a]
  smul_mem' c {v} hv i j a := by simp [hv i j a]

/-- Underlying carrier set of `TauCeti.RepSpace.arrowSocle`. -/
theorem arrowSocle_def (x : RepSpace k Q V) :
    (x.arrowSocle : Set (∀ i : Q, V i)) =
      { v | ∀ (i j : Q) (a : i ⟶ j), x i j a (v i) = 0 } := rfl

/-- Membership in `TauCeti.RepSpace.arrowSocle` is simultaneous annihilation by all arrows. -/
@[simp, grind =]
theorem mem_arrowSocle_iff (x : RepSpace k Q V) (v : ∀ i : Q, V i) :
    v ∈ x.arrowSocle ↔ ∀ (i j : Q) (a : i ⟶ j), x i j a (v i) = 0 := Iff.rfl

/-- Every vector in `x.arrowSocle` is annihilated by `x.evalPath p` along every path `p` of
positive length. -/
theorem evalPath_eq_zero_of_mem_arrowSocle {x : RepSpace k Q V} {v : ∀ i : Q, V i}
    (hv : v ∈ x.arrowSocle) {i j : Q} (p : _root_.Quiver.Path i j) (hp : 0 < p.length) :
    x.evalPath p (v i) = 0 := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | @cons m l q a ih =>
    rcases q with _ | ⟨r, b⟩
    · exact (mem_arrowSocle_iff x v).mp hv i l a
    · rw [evalPath_cons, LinearMap.comp_apply, ih (Nat.succ_pos _), map_zero]

end GeneralRing

end TauCeti.RepSpace

/-! ### Semigroup Levitzki theorem and non-vanishing of the arrow socle -/

namespace Module.End
private lemma map_pow_eq_self_of_map_eq_self {k M : Type*} [Ring k] [AddCommGroup M]
    [Module k M] {U : Submodule k M} {b : M →ₗ[k] M} (hb : U.map b = U) (n : ℕ) :
    U.map (b ^ n) = U := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x; rw [pow_succ', Submodule.mem_map]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hb ▸ Submodule.mem_map_of_mem
      (ih ▸ Submodule.mem_map_of_mem hy), fun hx ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp (hb.symm ▸ hx)
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp (ih.symm ▸ hz)
    exact ⟨y, hy, rfl⟩

/-- **Semigroup Levitzki Theorem**: over any field `k`, every multiplicative semigroup `S` of
nilpotent linear endomorphisms of a nontrivial finite-dimensional $k$-vector space `M` admits a
nonzero common kernel vector `v ≠ 0`. -/
theorem exists_ne_zero_forall_apply_eq_zero_of_isNilpotent
    {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [Nontrivial M] {S : Set (M →ₗ[k] M)}
    (hnil : ∀ s ∈ S, IsNilpotent s) (hmul : ∀ s ∈ S, ∀ t ∈ S, s.comp t ∈ S) :
    ∃ v : M, v ≠ 0 ∧ ∀ s ∈ S, s v = 0 := by
  let Inv : Submodule k M → Prop := fun W ↦ W ≠ ⊥ ∧ ∀ s ∈ S, W.map s ≤ W
  obtain ⟨_, ⟨⟨W, hW_ne, hW_inv⟩, rfl⟩, hW_min⟩ := Nat.lt_wfRel.wf.has_min
    (Set.range fun p : { W : Submodule k M // Inv W } ↦ Module.finrank k p.val)
    ⟨Module.finrank k (⊤ : Submodule k M), ⟨⟨⊤, top_ne_bot, fun _ _ ↦ le_top⟩, rfl⟩⟩
  by_cases hAll : ∀ s ∈ S, W.map s = ⊥
  · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    exact ⟨v, hv0, fun s hs ↦ by
      have hmem : s v ∈ W.map s := Submodule.mem_map_of_mem hvW
      rwa [hAll s hs, Submodule.mem_bot] at hmem⟩
  · push Not at hAll; obtain ⟨a₀, ha₀S, ha₀⟩ := hAll
    obtain ⟨_, ⟨⟨⟨a, haS⟩, ha_ne⟩, rfl⟩, ha_min⟩ := Nat.lt_wfRel.wf.has_min
      (Set.range fun q : { a : S // W.map a.val ≠ ⊥ } ↦ Module.finrank k (W.map q.val.val))
      ⟨Module.finrank k (W.map a₀), ⟨⟨⟨a₀, ha₀S⟩, ha₀⟩, rfl⟩⟩
    let U : Submodule k M := W.map a; have hUW : U ≤ W := hW_inv a haS
    let W₁ : Submodule k M := ⨆ s : S, U.map s.val
    by_cases hW₁_bot : W₁ = ⊥
    · obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha_ne
      exact ⟨u, hu0, fun s hs ↦ by
        have hmem : s u ∈ W₁ :=
          le_iSup (fun x : S ↦ U.map x.val) ⟨s, hs⟩ (Submodule.mem_map_of_mem huU)
        rwa [hW₁_bot, Submodule.mem_bot] at hmem⟩
    · have hW₁_eq : W₁ = W := Submodule.eq_of_le_of_finrank_le
        (iSup_le fun s ↦ (Submodule.map_mono hUW).trans (hW_inv s.val s.property))
        (Nat.not_lt.mp (hW_min (Module.finrank k W₁) ⟨⟨W₁, hW₁_bot, fun t ht ↦ by
          rw [Submodule.map_iSup]; exact iSup_le fun s ↦ by
            rw [← Submodule.map_comp]
            exact le_iSup (fun x : S ↦ U.map x.val) ⟨t.comp s.val, hmul t ht s.val s.property⟩⟩,
                rfl⟩))
      obtain ⟨s, hsS, has_ne⟩ : ∃ s ∈ S, U.map (a.comp s) ≠ ⊥ := by
        by_contra hnone; push Not at hnone; apply ha_ne; change U = ⊥
        dsimp [U]; rw [← hW₁_eq]; dsimp [W₁]; rw [Submodule.map_iSup]
        exact iSup_eq_bot.mpr fun s ↦ by rw [← Submodule.map_comp]; exact hnone s.val s.property
      let b : M →ₗ[k] M := a.comp s; have hbS : b ∈ S := hmul a haS s hsS
      have hbW_le : W.map b ≤ U := by
        dsimp [b, U]; rw [Submodule.map_comp]; exact Submodule.map_mono (hW_inv s hsS)
      have hbW_eq : W.map b = U := Submodule.eq_of_le_of_finrank_le hbW_le
        (Nat.not_lt.mp (ha_min (Module.finrank k (W.map b))
          ⟨⟨⟨b, hbS⟩, fun hbot ↦ has_ne (eq_bot_iff.mpr
            ((Submodule.map_mono hUW).trans (le_of_eq hbot)))⟩, rfl⟩))
      have hbb_eq : W.map (b.comp b) = U.map b := by rw [Submodule.map_comp, hbW_eq]
      have hbU_eq : U.map b = U := Submodule.eq_of_le_of_finrank_le
        ((Submodule.map_mono hUW).trans hbW_le) (by
          rw [← hbb_eq]; exact Nat.not_lt.mp (ha_min (Module.finrank k (W.map (b.comp b)))
            ⟨⟨⟨b.comp b, hmul b hbS b hbS⟩, hbb_eq ▸ fun hbot ↦ has_ne hbot⟩, rfl⟩))
      obtain ⟨n, hn⟩ := hnil b hbS
      exact False.elim (ha_ne (by
        change U = ⊥; rw [← map_pow_eq_self_of_map_eq_self hbU_eq n, hn, Submodule.map_zero]))

end Module.End

namespace TauCeti.RepSpace

universe u v w t
private noncomputable def pathEndMap {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (x : RepSpace k Q V) {i j : Q} (p : _root_.Quiver.Path i j) :
    (∀ l : Q, V l) →ₗ[k] (∀ l : Q, V l) where
  toFun v := Pi.single j (x.evalPath p (v i))
  map_add' u v := by simp [Pi.single_add]
  map_smul' c v := by simp [Pi.single_smul]

private lemma pathEndMap_comp {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (x : RepSpace k Q V) {i₁ j₁ i₂ j₂ : Q}
    (p₁ : _root_.Quiver.Path i₁ j₁) (p₂ : _root_.Quiver.Path i₂ j₂) :
    (pathEndMap x p₁).comp (pathEndMap x p₂) =
      if h : j₂ = i₁ then pathEndMap x (p₂.comp (h ▸ p₁)) else 0 := by
  ext v l; dsimp [pathEndMap]
  by_cases h : j₂ = i₁
  · subst h; simp [evalPath_comp]
  · simp [h]

private lemma pathEndMap_pow_succ {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (x : RepSpace k Q V) {i : Q} (p : _root_.Quiver.Path i i) (n : ℕ) (v : ∀ l : Q, V l) :
    ((pathEndMap x p) ^ (n + 1)) v = Pi.single i (((x.evalPath p) ^ (n + 1)) (v i)) := by
  induction n with
  | zero => simp [pathEndMap]
  | succ n ih =>
    rw [pow_succ']; change pathEndMap x p ((pathEndMap x p ^ (n + 1)) v) = _
    rw [ih]; dsimp [pathEndMap]; simp [pow_succ']

private lemma isNilpotent_pathEndMap {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (x : RepSpace k Q V) (hx : x.IsNilpotent) {i j : Q}
    (p : _root_.Quiver.Path i j) (hp : 0 < p.length) :
    _root_.IsNilpotent (pathEndMap x p) := by
  by_cases hij : i = j
  · subst hij; obtain ⟨n, hn⟩ := hx i p hp
    cases n with
    | zero =>
      refine ⟨1, ?_⟩; ext v l
      rw [pathEndMap_pow_succ, pow_one, LinearMap.zero_apply, Pi.zero_apply, pow_zero] at *
      have hzero : x.evalPath p (v i) = 0 := LinearMap.congr_fun hn (x.evalPath p (v i))
      rw [hzero, Pi.single_zero, Pi.zero_apply]
    | succ n =>
      refine ⟨n + 1, ?_⟩; ext v l
      rw [pathEndMap_pow_succ, hn, LinearMap.zero_apply, Pi.single_zero, LinearMap.zero_apply,
        Pi.zero_apply]
  · refine ⟨2, ?_⟩; rw [sq]; change (pathEndMap x p).comp (pathEndMap x p) = 0
    rw [pathEndMap_comp, dite_eq_right fun h ↦ absurd h.symm hij]

/-- **Non-Vanishing of the Arrow Socle**: over any field `k`, every nilpotent finite-dimensional
representation `x` on a finite quiver `Q` with at least one nontrivial vertex space has a
non-trivial arrow socle `x.arrowSocle ≠ ⊥`. -/
theorem arrowSocle_ne_bot_of_isNilpotent {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]
    [Finite Q] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)] (x : RepSpace k Q V) (hx : x.IsNilpotent)
    (hne : ∃ i : Q, Nontrivial (V i)) :
    x.arrowSocle ≠ ⊥ := by
  classical
  cases nonempty_fintype Q; obtain ⟨i₀, hi₀⟩ := hne
  have hnt : Nontrivial (∀ i : Q, V i) := by
    obtain ⟨w₀, w₁, hw⟩ := exists_pair_ne (V i₀)
    exact ⟨⟨Pi.single i₀ w₀, Pi.single i₀ w₁, fun h ↦ hw (by simpa using congrFun h i₀)⟩⟩
  let S : Set ((∀ i : Q, V i) →ₗ[k] (∀ i : Q, V i)) :=
    { T | T = 0 ∨ ∃ (i j : Q) (p : _root_.Quiver.Path i j), 0 < p.length ∧ T = pathEndMap x p }
  obtain ⟨v, hv0, hvS⟩ := Module.End.exists_ne_zero_forall_apply_eq_zero_of_isNilpotent
    (S := S) (by rintro s (rfl | ⟨i, j, p, hp, rfl⟩); exacts [_root_.IsNilpotent.zero,
      isNilpotent_pathEndMap x hx p hp])
    (by
      rintro s (rfl | ⟨i₁, j₁, p₁, hp₁, rfl⟩) t (rfl | ⟨i₂, j₂, p₂, hp₂, rfl⟩)
      · exact Or.inl (LinearMap.zero_comp _)
      · exact Or.inl (LinearMap.zero_comp _)
      · exact Or.inl (LinearMap.comp_zero _)
      · rw [pathEndMap_comp]; split_ifs with h
        · subst h
          exact Or.inr ⟨i₂, j₁, p₂.comp p₁, by rw [_root_.Quiver.Path.length_comp]; omega, rfl⟩
        · exact Or.inl rfl)
  intro hbot; apply hv0
  have hmem : v ∈ x.arrowSocle := (mem_arrowSocle_iff x v).mpr fun i j a ↦ by
    have happ := hvS (pathEndMap x a.toPath) (Or.inr ⟨i, j, a.toPath, by simp, rfl⟩)
    simpa [pathEndMap] using congrFun happ j
  rwa [hbot, Submodule.mem_bot] at hmem

end TauCeti.RepSpace

/-! ### Ordered dimension decompositions and the nullcone exponent -/

namespace Quiver

/-- An **ordered dimension decomposition** of `d : Q → ℕ` is a list of nonzero dimension vectors
`ds : List (Q → ℕ)` summing to `d`. -/
abbrev OrderedDimDecomp (Q : Type*) (d : Q → ℕ) : Type _ :=
  { ds : List (Q → ℕ) // (∀ e ∈ ds, e ≠ 0) ∧ ds.sum = d }

/-- For a nonzero dimension vector `d : Q → ℕ`, `orderedDimDecomps Q d` decomposes by peeling off
the last nonzero part `e ≤ d` via `rest ++ [e]`. -/
theorem orderedDimDecomps_ne_zero_eq (Q : Type*) [Fintype Q] [DecidableEq Q]
    {d : Q → ℕ} (hd : d ≠ 0) :
    orderedDimDecomps Q d =
      (((Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)).erase 0).sigma
        (fun e ↦ orderedDimDecomps Q (d - e))).image (fun p ↦ p.2 ++ [p.1]) := by
  ext ds; rw [mem_orderedDimDecomps, Finset.mem_image]; constructor
  · rintro ⟨hne, hsum⟩
    cases hrev : ds.reverse with
    | nil => exact absurd (hsum ▸ List.reverse_eq_nil_iff.mp hrev ▸ rfl) hd.symm
    | cons e rest_rev =>
      have hds : ds = rest_rev.reverse ++ [e] := by
        rw [← List.reverse_reverse ds, hrev, List.reverse_cons]
      have hsum' : rest_rev.reverse.sum + e = d := by simpa [hds, List.sum_append] using hsum
      have he_le : ∀ i : Q, e i ≤ d i := fun i ↦ by
        have := congrFun hsum' i; simp only [Pi.add_apply] at this; omega
      refine ⟨⟨e, rest_rev.reverse⟩, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr
        ⟨hne e (hds ▸ List.mem_append_right _ List.mem_cons_self),
          Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (he_le i)⟩,
        (mem_orderedDimDecomps Q (d - e) rest_rev.reverse).mpr
          ⟨fun f hf ↦ hne f (hds ▸ List.mem_append_left _ hf), funext fun i ↦ by
            have := congrFun hsum' i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega⟩⟩,
        hds.symm⟩
  · rintro ⟨⟨e, rest⟩, hp, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_erase, Fintype.mem_piFinset, mem_orderedDimDecomps] at hp
    rcases hp with ⟨⟨he_ne, he_le⟩, ⟨hrest_ne, hrest_sum⟩⟩
    exact ⟨fun f hf ↦ (List.mem_append.mp hf).elim (hrest_ne f) fun h ↦
      (List.mem_singleton.mp h) ▸ he_ne, by
      rw [List.sum_append, List.sum_singleton, hrest_sum]
      exact funext fun i ↦ Nat.sub_add_cancel (Finset.mem_Iic.mp (he_le i))⟩

/-- The $q$-exponent
$\sum_{k} \sum_{i \in Q_0} \binom{d^k_i}{2} +
\sum_{k < l} \sum_{i, j \in Q_0} |Q_1(i, j)| d^k_i d^l_j$
of an ordered dimension decomposition `ds : List (Q → ℕ)`. -/
def nullconeExponent (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (ds : List (Q → ℕ)) : ℕ :=
  (ds.map fun e ↦ ∑ i : Q, (e i).choose 2).sum +
    (ds.tails.map fun t ↦ match t with
      | [] => 0
      | e :: rest =>
        (rest.map fun f ↦ ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (e i * f j)).sum).sum

/-- `nullconeExponent` vanishes on the empty decomposition `[]`. -/
@[simp, grind =]
theorem nullconeExponent_nil (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    nullconeExponent Q [] = 0 := rfl

private lemma sum_map_arrow_mul_left (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (e : Q → ℕ) (rest : List (Q → ℕ)) :
    (rest.map fun f ↦ ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (e i * f j)).sum =
      ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (e i * rest.sum j) := by
  induction rest with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.add_apply]
    simp_rw [mul_add, Finset.sum_add_distrib]

/-- Recursive expansion of `Quiver.nullconeExponent` on `e :: rest`. -/
@[simp, grind =]
theorem nullconeExponent_cons (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (e : Q → ℕ) (rest : List (Q → ℕ)) :
    nullconeExponent Q (e :: rest) =
      (∑ i : Q, (e i).choose 2) +
        (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (e i * rest.sum j)) +
        nullconeExponent Q rest := by
  dsimp [nullconeExponent]; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
  dsimp only; rw [sum_map_arrow_mul_left]; omega

/-- Appending a single dimension vector `e` at the end of `rest` adds
$\sum_i \binom{e_i}{2} + \sum_{i, j} |Q_1(i, j)| (\mathrm{rest.sum}_i \cdot e_j)$ to
`Quiver.nullconeExponent`. -/
theorem nullconeExponent_append_singleton (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (rest : List (Q → ℕ)) (e : Q → ℕ) :
    nullconeExponent Q (rest ++ [e]) =
      nullconeExponent Q rest + (∑ i : Q, (e i).choose 2) +
        ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (rest.sum i * e j) := by
  induction rest with
  | nil => simp
  | cons f fs ih =>
    rw [List.cons_append, nullconeExponent_cons, ih, nullconeExponent_cons]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply]
    rw [show (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (f i * (fs.sum j + e j))) =
        (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (f i * fs.sum j)) +
          (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (f i * e j)) by
        simp_rw [mul_add, Finset.sum_add_distrib],
      show (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((f i + fs.sum i) * e j)) =
        (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (f i * e j)) +
          (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * (fs.sum i * e j)) by
        simp_rw [add_mul, mul_add, Finset.sum_add_distrib]]
    omega

private lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, ih,
      Nat.choose_succ_succ b 1, Nat.choose_one_right]; ring

private lemma sum_map_eulerForm_right (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (e : Q → ℕ) (rest : List (Q → ℕ)) :
    (rest.map fun f ↦ TauCeti.eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (f i : ℤ))).sum =
      TauCeti.eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (rest.sum i : ℤ)) := by
  induction rest with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, List.sum_cons, ih, show (fun i ↦ (((f :: fs).sum i : ℕ) : ℤ)) =
      (fun i ↦ (f i : ℤ)) + (fun i ↦ (fs.sum i : ℤ)) from funext fun i ↦ by simp, map_add]

/-- **Integer-Cast Euler-Form Formula for the Nullcone Exponent**: when `ds.sum = d`,
`nullconeExponent Q ds` equals
$\sum_{i \in Q_0} \binom{d_i}{2} - \sum_{k < l} \langle d^k, d^l \rangle$. -/
theorem nullconeExponent_eq_intCast (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {ds : List (Q → ℕ)} {d : Q → ℕ} (hsum : ds.sum = d) :
    (nullconeExponent Q ds : ℤ) =
      (∑ i : Q, ((d i).choose 2 : ℤ)) -
        (ds.tails.map fun t ↦ match t with
          | [] => 0
          | e :: rest =>
            (rest.map fun f ↦
              TauCeti.eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (f i : ℤ))).sum).sum := by
  subst hsum; induction ds with
  | nil => simp
  | cons e rest ih =>
    rw [nullconeExponent_cons]; push_cast; rw [ih, List.tails_cons, List.map_cons, List.sum_cons]
    dsimp only; rw [sum_map_eulerForm_right, TauCeti.eulerForm_eq_sum_card]
    have hchoose : (∑ i : Q, (((e :: rest).sum i).choose 2 : ℤ)) =
        (∑ i : Q, ((e i).choose 2 : ℤ)) + (∑ i : Q, ((rest.sum i).choose 2 : ℤ)) +
          ∑ i : Q, (e i : ℤ) * (rest.sum i : ℤ) := by
      simp only [List.sum_cons, Pi.add_apply, choose_two_add, Nat.cast_add, Nat.cast_mul,
        Finset.sum_add_distrib]
    simp only [List.sum_cons] at hchoose ⊢; rw [hchoose]; ring

end Quiver

/-! ### Nullcone counting polynomial and subspace-filtration recurrence -/

namespace Quiver
private def qBinomAltAux {R : Type*} [CommRing R] (q : R) (m k : ℕ) : R :=
  (-1 : R) ^ k * q ^ (k + 1).choose 2 * qBinom q m k

private lemma qBinomAltAux_succ {R : Type*} [CommRing R] (q : R) (m k : ℕ) :
    (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q (m + 1) (k + 1) =
      qBinomAltAux q m (k + 1) - qBinomAltAux q m k := by
  rw [qBinom_succ_succ]; dsimp [qBinomAltAux]
  rw [(by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm] :
    (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1)), pow_add, pow_succ]; ring

/-- **Alternating $q$-Binomial Theorem at $t = 1$**: in any commutative ring $R$,
$\sum_{k=0}^m (-1)^k q^{\binom{k}{2}} \binom{m}{k}_q = \delta_{m, 0}$. -/
theorem qBinom_alternating_sum {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q m k) =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Finset.sum_range_succ']
    simp only [pow_zero, mul_one, qBinom_zero_right]
    rw [show (∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q (m + 1) (k + 1)) =
        qBinomAltAux q m (m + 1) - qBinomAltAux q m 0 by
      simp_rw [qBinomAltAux_succ]; exact Finset.sum_range_sub (qBinomAltAux q m) (m + 1),
      show qBinomAltAux q m (m + 1) = 0 by
        dsimp [qBinomAltAux]; rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), mul_zero],
      show qBinomAltAux q m 0 = 1 by simp [qBinomAltAux]]
    simp

private noncomputable def qFacPoly (n : ℕ) : Polynomial ℤ :=
  ∏ r ∈ Finset.range n, (Polynomial.X ^ (r + 1) - 1)

private lemma qFacPoly_ne_zero (n : ℕ) : qFacPoly n ≠ 0 := by
  rw [qFacPoly, Finset.prod_ne_zero_iff]; intro r _ h
  have hdeg := congrArg Polynomial.natDegree h
  rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
  exact Nat.succ_ne_zero r hdeg

private lemma qFacPoly_succ (n : ℕ) :
    qFacPoly (n + 1) = (Polynomial.X ^ (n + 1) - 1) * qFacPoly n := by
  rw [qFacPoly, Finset.prod_range_succ, mul_comm]; rfl

private lemma qBinom_X_mul_qFacPoly (n k : ℕ) (hk : k ≤ n) :
    qBinom Polynomial.X n k * qFacPoly k * qFacPoly (n - k) = qFacPoly n := by
  induction k with
  | zero => simp [qFacPoly]
  | succ k ih =>
    rw [qFacPoly_succ k, show qBinom Polynomial.X n (k + 1) *
        ((Polynomial.X ^ (k + 1) - 1) * qFacPoly k) * qFacPoly (n - (k + 1)) =
      (qBinom Polynomial.X n (k + 1) * (Polynomial.X ^ (k + 1) - 1)) * qFacPoly k *
        qFacPoly (n - (k + 1)) by ring, qBinom_mul_pow_sub_one_ring Polynomial.X n k,
      show qBinom Polynomial.X n k * (Polynomial.X ^ (n - k) - 1) * qFacPoly k *
        qFacPoly (n - (k + 1)) =
      qBinom Polynomial.X n k * qFacPoly k *
        ((Polynomial.X ^ ((n - (k + 1)) + 1) - 1) * qFacPoly (n - (k + 1))) by
        rw [show n - (k + 1) + 1 = n - k by omega]; ring,
      ← qFacPoly_succ (n - (k + 1)), show n - (k + 1) + 1 = n - k by omega]
    exact ih (Nat.le_of_succ_le hk)

private lemma qBinom_X_trinomial_prod (x y z : ℕ) :
    qBinom Polynomial.X (x + y + z) x * qBinom Polynomial.X (y + z) z *
      (qFacPoly x * qFacPoly y * qFacPoly z) = qFacPoly (x + y + z) := by
  have h1 := qBinom_X_mul_qFacPoly (x + y + z) x (by omega)
  have h2 := qBinom_X_mul_qFacPoly (y + z) z (Nat.le_add_left z y)
  rw [show y + z - z = y by omega] at h2; rw [show x + y + z - x = y + z by omega] at h1
  rw [show qBinom Polynomial.X (x + y + z) x * qBinom Polynomial.X (y + z) z *
      (qFacPoly x * qFacPoly y * qFacPoly z) =
    (qBinom Polynomial.X (x + y + z) x * qFacPoly x) *
      (qBinom Polynomial.X (y + z) z * qFacPoly z * qFacPoly y) by ring, h2, h1]

/-- **$q$-Trinomial Commutation Identity**: in any commutative ring $R$,
$\binom{x + y + z}{x}_q \binom{y + z}{z}_q = \binom{x + y + z}{z}_q \binom{x + y}{x}_q$. -/
theorem qBinom_mul_qBinom_comm {R : Type*} [CommRing R] (q : R) (x y z : ℕ) :
    qBinom q (x + y + z) x * qBinom q (y + z) z =
      qBinom q (x + y + z) z * qBinom q (x + y) x := by
  have hpoly : qBinom (Polynomial.X : Polynomial ℤ) (x + y + z) x *
      qBinom (Polynomial.X : Polynomial ℤ) (y + z) z =
      qBinom (Polynomial.X : Polynomial ℤ) (x + y + z) z *
        qBinom (Polynomial.X : Polynomial ℤ) (x + y) x := by
    apply mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (qFacPoly_ne_zero x) (qFacPoly_ne_zero y)) (qFacPoly_ne_zero z))
    have h1 := qBinom_X_trinomial_prod x y z; have h2 := qBinom_X_trinomial_prod z y x
    rw [show z + y + x = x + y + z by omega, show y + x = x + y by omega, show
      qFacPoly z * qFacPoly y * qFacPoly x = qFacPoly x * qFacPoly y * qFacPoly z by ring] at h2
    exact h1.trans h2.symm
  let φ : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hX : φ Polynomial.X = q := by simp [φ]
  simpa only [φ, map_mul, RingHom.map_qBinom, hX] using congrArg φ hpoly

private def listQBinom {R : Type*} [CommRing R] (q : R) : List ℕ → R
  | [] => 1
  | a :: as => qBinom q (a + as.sum) a * listQBinom q as

private lemma listQBinom_append_singleton {R : Type*} [CommRing R] (q : R)
    (ns : List ℕ) (a : ℕ) :
    listQBinom q (ns ++ [a]) = qBinom q (ns.sum + a) a * listQBinom q ns := by
  induction ns with
  | nil => simp [listQBinom]
  | cons b bs ih =>
    rw [List.cons_append, listQBinom, ih, listQBinom, List.sum_append, List.sum_singleton,
      List.sum_cons, ← mul_assoc]
    conv_lhs => rw [← add_assoc]
    rw [qBinom_mul_qBinom_comm q b bs.sum a, mul_assoc]

/-- Summand of the nullcone counting polynomial attached to an ordered dimension decomposition
`ds : List (Q → ℕ)` of `d : Q → ℕ`. -/
noncomputable def nullconeSummand (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) (ds : List (Q → ℕ)) : Polynomial ℤ :=
  (-1 : Polynomial ℤ) ^ (∑ i : Q, d i + ds.length) *
    Polynomial.X ^ nullconeExponent Q ds *
    ∏ i : Q, ∏ k : Fin ds.length, qBinom Polynomial.X ((ds.drop k).sum i) (ds[k] i)

/-- Explicit counting polynomial $n_d(X) \in \mathbb{Z}[X]$ of nilpotent representations of a
finite quiver `Q` of dimension vector `d`. -/
noncomputable def nullconeCountingPoly (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) : Polynomial ℤ :=
  let _ := Classical.decEq Q
  ∑ ds ∈ orderedDimDecomps Q d, nullconeSummand Q d ds

/-- Expression of `Quiver.nullconeCountingPoly` as a sum over `Quiver.orderedDimDecomps Q d`. -/
theorem nullconeCountingPoly_eq_sum_orderedDimDecomps (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    nullconeCountingPoly Q d =
      ∑ ds ∈ orderedDimDecomps Q d, nullconeSummand Q d ds := by
  rw [nullconeCountingPoly]
  convert rfl

/-- For the zero dimension vector `0 : Q → ℕ`, `Quiver.nullconeCountingPoly Q 0 = 1`. -/
@[simp]
theorem nullconeCountingPoly_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] :
    nullconeCountingPoly Q 0 = 1 := by
  classical
  rw [nullconeCountingPoly_eq_sum_orderedDimDecomps, orderedDimDecomps_zero, Finset.sum_singleton]
  simp [nullconeSummand]

private lemma list_sum_map_eval {Q : Type*} (l : List (Q → ℕ)) (i : Q) :
    (l.map (· i)).sum = l.sum i := by
  induction l with | nil => simp | cons a as ih => simp [ih]

private lemma prod_qBinom_map_eval {Q : Type*} (q : Polynomial ℤ) (l : List (Q → ℕ)) (i : Q) :
    (∏ k : Fin l.length, qBinom q ((l.drop k).sum i) (l[k] i)) =
      listQBinom q (l.map (· i)) := by
  induction l with
  | nil => simp [listQBinom]
  | cons a as ih =>
    rw [List.map_cons, listQBinom, ← ih, list_sum_map_eval]
    change (∏ k : Fin (as.length + 1), qBinom q (((a :: as).drop k).sum i) ((a :: as)[k] i)) = _
    rw [Fin.prod_univ_succ]; rfl

private lemma prod_qBinom_append_singleton (Q : Type*) [Fintype Q]
    {d e : Q → ℕ} (hle : ∀ i : Q, e i ≤ d i) (rest : List (Q → ℕ)) (hsum : rest.sum = d - e)
    (q : Polynomial ℤ) :
    (∏ i : Q, ∏ k : Fin (rest ++ [e]).length,
        qBinom q (((rest ++ [e]).drop k).sum i) ((rest ++ [e])[k] i)) =
      (∏ i : Q, qBinom q (d i) (e i)) *
        (∏ i : Q, ∏ k : Fin rest.length, qBinom q ((rest.drop k).sum i) (rest[k] i)) := by
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [prod_qBinom_map_eval, prod_qBinom_map_eval, List.map_append, List.map_singleton,
    listQBinom_append_singleton, list_sum_map_eval, hsum, Pi.sub_apply, Nat.sub_add_cancel (hle i)]

private lemma nullconeSummand_append_singleton (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {d e : Q → ℕ} (hle : ∀ i : Q, e i ≤ d i)
    (rest : List (Q → ℕ)) (hsum : rest.sum = d - e) :
    nullconeSummand Q d (rest ++ [e]) =
      - ((-1 : Polynomial ℤ) ^ (∑ i : Q, e i) *
          Polynomial.X ^
            ((∑ i : Q, (e i).choose 2) +
              ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
          (∏ i : Q, qBinom Polynomial.X (d i) (e i)) *
          nullconeSummand Q (d - e) rest) := by
  dsimp [nullconeSummand]
  have hd_eq : (∑ i : Q, d i) = (∑ i : Q, e i) + (∑ i : Q, (d i - e i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Nat.add_sub_of_le (hle i)).symm
  rw [show (-1 : Polynomial ℤ) ^ (∑ i : Q, d i + (rest ++ [e]).length) =
      - ((-1 : Polynomial ℤ) ^ (∑ i : Q, e i) *
        (-1 : Polynomial ℤ) ^ (∑ i : Q, (d i - e i) + rest.length)) by
      rw [hd_eq, List.length_append, List.length_singleton,
        (by omega : (∑ i : Q, e i) + (∑ i : Q, (d i - e i)) + (rest.length + 1) =
          (∑ i : Q, e i) + ((∑ i : Q, (d i - e i)) + rest.length) + 1), pow_succ, pow_add]; ring,
    show nullconeExponent Q (rest ++ [e]) = ((∑ i : Q, (e i).choose 2) +
        ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) + nullconeExponent Q rest by
      rw [nullconeExponent_append_singleton, hsum]; simp only [Pi.sub_apply]; omega,
    pow_add]
  erw [prod_qBinom_append_singleton Q hle rest hsum Polynomial.X]
  simp only [Fin.getElem_fin]; ring

/-- **Subspace-Filtration Recurrence for `Quiver.nullconeCountingPoly`**: for every nonzero
dimension vector `d : Q → ℕ`,
$\sum_{0 \le e \le d} (-1)^{\sum_i e_i} X^{\sum_i \binom{e_i}{2} +
\sum_{i, j} |Q_1(i, j)| (d_i - e_i) e_j} \left(\prod_{i \in Q_0} \binom{d_i}{e_i}_X\right)
n_{d - e}(X) = 0$. -/
theorem nullconeCountingPoly_recurrence (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {d : Q → ℕ} (hd : d ≠ 0) :
    (∑ e ∈ Fintype.piFinset fun i : Q ↦ Finset.Iic (d i),
      (-1 : Polynomial ℤ) ^ (∑ i : Q, e i) *
        Polynomial.X ^
          ((∑ i : Q, (e i).choose 2) +
            ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
        (∏ i : Q, qBinom Polynomial.X (d i) (e i)) *
        nullconeCountingPoly Q (d - e)) = 0 := by
  let box := Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)
  let F : (Q → ℕ) → Polynomial ℤ := fun e ↦
    (-1 : Polynomial ℤ) ^ (∑ i : Q, e i) *
      Polynomial.X ^
        ((∑ i : Q, (e i).choose 2) +
          ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
      (∏ i : Q, qBinom Polynomial.X (d i) (e i)) * nullconeCountingPoly Q (d - e)
  have hn_val : nullconeCountingPoly Q d = - ∑ e ∈ box.erase 0, F e := by
    rw [nullconeCountingPoly_eq_sum_orderedDimDecomps, orderedDimDecomps_ne_zero_eq Q hd,
      Finset.sum_image]
    · rw [Finset.sum_sigma, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he ↦ (Finset.sum_congr rfl fun rest hrest ↦
        nullconeSummand_append_singleton Q (fun i ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp
          (Finset.mem_of_mem_erase he) i)) rest
          ((mem_orderedDimDecomps Q (d - e) rest).mp hrest).2).trans
        (by rw [Finset.sum_neg_distrib, ← Finset.mul_sum,
          ← nullconeCountingPoly_eq_sum_orderedDimDecomps])
    · rintro ⟨e₁, r₁⟩ _ ⟨e₂, r₂⟩ _ heq
      have hrev := congrArg List.reverse heq
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq] at hrev
      exact Sigma.ext hrev.1 (heq_of_eq (List.reverse_injective hrev.2))
  rw [← Finset.add_sum_erase box F ((Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_Iic.mpr (Nat.zero_le (d i))) : (0 : Q → ℕ) ∈ box),
    show F 0 = nullconeCountingPoly Q d by
      simp [F, show d - 0 = d from funext fun i ↦ Nat.sub_zero (d i)], hn_val, neg_add_cancel]

end Quiver

/-! ### Finite-field point counting and Euler-twisted inverse identity -/

namespace Quiver
private lemma eval_nullconeCountingPoly_recurrence (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] {d : Q → ℕ} (hd : d ≠ 0) (q : ℤ) :
    (∑ e ∈ Fintype.piFinset fun i : Q ↦ Finset.Iic (d i),
      (-1 : ℤ) ^ (∑ i : Q, e i) *
        q ^
          ((∑ i : Q, (e i).choose 2) +
            ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
        (∏ i : Q, qBinom q (d i) (e i)) * (nullconeCountingPoly Q (d - e)).eval q) = 0 := by
  have h := congrArg (Polynomial.eval q) (nullconeCountingPoly_recurrence Q hd)
  change (Polynomial.evalRingHom q) _ = (Polynomial.evalRingHom q) 0 at h
  rw [map_sum, map_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ ↦ ?_) h
  have hX : (Polynomial.evalRingHom q) Polynomial.X = q := Polynomial.eval_X
  simp only [map_mul, map_pow, map_neg, RingHom.map_one, map_prod, hX]
  refine congrArg (· * (nullconeCountingPoly Q (d - e)).eval q)
    (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [RingHom.map_qBinom (Polynomial.evalRingHom q) Polynomial.X (d i) (e i), hX]

private lemma isNilpotent_prodUpper {Fq E U : Type*} [Field Fq] [AddCommGroup E] [Module Fq E]
    [AddCommGroup U] [Module Fq U] (B : U →ₗ[Fq] E) (A : U →ₗ[Fq] U) :
    _root_.IsNilpotent ((B.prod A).comp (LinearMap.snd Fq E U)) ↔ _root_.IsNilpotent A := by
  let T : (E × U) →ₗ[Fq] (E × U) := (B.prod A).comp (LinearMap.snd Fq E U)
  have hpow : ∀ (n : ℕ) (z : E) (u : U),
      (T ^ (n + 1)) (z, u) = (B ((A ^ n) u), (A ^ (n + 1)) u) := by
    intro n; induction n with
    | zero => intro z u; simp [T]
    | succ n ih =>
      intro z u; rw [pow_succ']; change T ((T ^ (n + 1)) (z, u)) = _; rw [ih z u]
      change (B ((A ^ (n + 1)) u), (A * A ^ (n + 1)) u) = _; rw [← pow_succ']
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · cases n with
    | zero => exact ⟨0, LinearMap.ext fun u ↦ by
        simpa [pow_zero] using congrArg Prod.snd (LinearMap.congr_fun hn (0, u))⟩
    | succ n => exact ⟨n + 1, LinearMap.ext fun u ↦ by
        have hv : ((T ^ (n + 1)) (0, u)).2 = 0 := congrArg Prod.snd (LinearMap.congr_fun hn (0, u))
        rwa [hpow n 0 u] at hv⟩
  · cases n with
    | zero =>
      refine ⟨2, LinearMap.ext fun ⟨z, u⟩ ↦ ?_⟩; rw [hpow 1 z u, pow_zero] at *
      have hu : u = 0 := by simpa using LinearMap.congr_fun hn u
      subst hu; simp
    | succ n =>
      refine ⟨n + 2, LinearMap.ext fun ⟨z, u⟩ ↦ ?_⟩; rw [hpow (n + 1) z u,
        show (A ^ (n + 1 + 1)) u = 0 by
          rw [pow_succ']; change A ((A ^ (n + 1)) u) = 0; rw [hn, LinearMap.zero_apply, map_zero],
        hn, LinearMap.zero_apply, map_zero]; rfl

private noncomputable def subspaceProdSplitEquiv {Fq V : Type*} [Field Fq] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (W : Submodule Fq V) {m n : ℕ}
    (hm : Module.finrank Fq W = m) (hn : Module.finrank Fq V = n) :
    V ≃ₗ[Fq] ((Fin m → Fq) × (Fin (n - m) → Fq)) :=
  let C : Submodule Fq V := (Submodule.exists_isCompl W).choose
  let hcompl : IsCompl W C := (Submodule.exists_isCompl W).choose_spec
  let hfinC : Module.finrank Fq C = n - m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl; omega
  (Submodule.prodEquivOfIsCompl W C hcompl).symm.trans
    ((LinearEquiv.ofFinrankEq W (Fin m → Fq) (by rw [hm, Module.finrank_fin_fun])).prodCongr
      (LinearEquiv.ofFinrankEq C (Fin (n - m) → Fq) (by rw [hfinC, Module.finrank_fin_fun])))

private lemma subspaceProdSplitEquiv_mem_iff {Fq V : Type*} [Field Fq] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (W : Submodule Fq V) {m n : ℕ}
    (hm : Module.finrank Fq W = m) (hn : Module.finrank Fq V = n) (v : V) :
    v ∈ W ↔ (subspaceProdSplitEquiv W hm hn v).2 = 0 := by
  dsimp [subspaceProdSplitEquiv]
  set C : Submodule Fq V := (Submodule.exists_isCompl W).choose
  set hcompl : IsCompl W C := (Submodule.exists_isCompl W).choose_spec
  have hfinC : Module.finrank Fq C = n - m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl; omega
  set e0 := Submodule.prodEquivOfIsCompl W C hcompl
  set eC := LinearEquiv.ofFinrankEq C (Fin (n - m) → Fq) (by rw [hfinC, Module.finrank_fin_fun])
  set p := e0.symm v; have hp_eq : v = (p.1 : V) + (p.2 : V) := (e0.apply_symm_apply v).symm
  change v ∈ W ↔ eC p.2 = 0; rw [eC.map_eq_zero_iff]
  refine ⟨fun hv ↦ ?_, fun hp2 ↦ by rw [hp_eq, hp2, Submodule.coe_zero, add_zero]; exact
      p.1.property⟩
  have hp2W' : (p.2 : V) ∈ (⊥ : Submodule Fq V) := hcompl.inf_eq_bot ▸ Submodule.mem_inf.mpr
    ⟨(show v - (p.1 : V) = (p.2 : V) by rw [hp_eq]; abel) ▸ sub_mem hv p.1.property, p.2.property⟩
  rw [Submodule.mem_bot] at hp2W'; exact Subtype.ext hp2W'

private lemma evalPath_split_aux {Fq Q : Type*} [Field Fq] [Quiver Q]
    {V E U : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module Fq (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module Fq (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module Fq (U i)]
    (ψ : ∀ i : Q, V i ≃ₗ[Fq] (E i × U i)) (x : TauCeti.RepSpace Fq Q V)
    (topMap : ∀ i j : Q, (i ⟶ j) → (U i →ₗ[Fq] E j)) (botRep : TauCeti.RepSpace Fq Q U)
    (hx : ∀ (i j : Q) (a : i ⟶ j) (v : V i),
      ψ j (x i j a v) = (topMap i j a (ψ i v).2, botRep i j a (ψ i v).2))
    {i l : Q} (p : _root_.Quiver.Path i l) (hp : 0 < p.length) :
    ∃ B : U i →ₗ[Fq] E l, ∀ v : V i,
      ψ l (x.evalPath p v) = (B (ψ i v).2, botRep.evalPath p (ψ i v).2) := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | @cons m l q a ih =>
    rcases q with _ | ⟨r, b⟩
    · exact ⟨topMap i l a, fun v ↦ by simpa using hx i l a v⟩
    · obtain ⟨Bq, hBq⟩ := ih (Nat.succ_pos _)
      refine ⟨(topMap m l a).comp (botRep.evalPath (r.cons b)), fun v ↦ ?_⟩
      rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply, hx m l a, hBq v]; simp

private noncomputable def repSpaceAnnihilatingSplitEquiv {Fq Q : Type*} [Field Fq] [Quiver Q]
    (d e : Q → ℕ) (W : ∀ i : Q, Submodule Fq (Fin (d i) → Fq))
    (he : ∀ i : Q, Module.finrank Fq (W i) = e i) :
    { x : TauCeti.dimensionRepSpace Fq Q d //
        x.IsNilpotent ∧
          ∀ (i j : Q) (a : i ⟶ j) (w : Fin (d i) → Fq), w ∈ W i → x i j a w = 0 } ≃
      (∀ i j : Q, (i ⟶ j) → ((Fin (d i - e i) → Fq) →ₗ[Fq] (Fin (e j) → Fq))) ×
        { y : TauCeti.dimensionRepSpace Fq Q (d - e) // y.IsNilpotent } := by
  let V : Q → Type _ := fun i ↦ Fin (d i) → Fq
  let E : Q → Type _ := fun i ↦ Fin (e i) → Fq
  let U : Q → Type _ := fun i ↦ Fin (d i - e i) → Fq
  let ψ : ∀ i : Q, V i ≃ₗ[Fq] (E i × U i) := fun i ↦
    subspaceProdSplitEquiv (W i) (he i) (Module.finrank_fin_fun (R := Fq) (n := d i))
  let toTop : TauCeti.dimensionRepSpace Fq Q d →
      (∀ i j : Q, (i ⟶ j) → (U i →ₗ[Fq] E j)) := fun x i j a ↦
    (LinearMap.fst Fq (E j) (U j)).comp ((ψ j).toLinearMap.comp
      ((x i j a).comp ((ψ i).symm.toLinearMap.comp (LinearMap.inr Fq (E i) (U i)))))
  let toBot : TauCeti.dimensionRepSpace Fq Q d → TauCeti.dimensionRepSpace Fq Q (d - e) :=
    fun x i j a ↦ (LinearMap.snd Fq (E j) (U j)).comp ((ψ j).toLinearMap.comp
      ((x i j a).comp ((ψ i).symm.toLinearMap.comp (LinearMap.inr Fq (E i) (U i)))))
  let ofPair : (∀ i j : Q, (i ⟶ j) → (U i →ₗ[Fq] E j)) →
      TauCeti.dimensionRepSpace Fq Q (d - e) → TauCeti.dimensionRepSpace Fq Q d :=
    fun topMap botRep i j a ↦ (ψ j).symm.toLinearMap.comp (((topMap i j a).prod (botRep i j a)).comp
      ((LinearMap.snd Fq (E i) (U i)).comp (ψ i).toLinearMap))
  have hof : ∀ topMap botRep i j a (v : V i),
      ψ j (ofPair topMap botRep i j a v) = (topMap i j a (ψ i v).2, botRep i j a (ψ i v).2) :=
    fun topMap botRep i j a v ↦ by dsimp [ofPair]; rw [LinearEquiv.apply_symm_apply]; rfl
  have hx_snd : ∀ (x : TauCeti.dimensionRepSpace Fq Q d)
      (hxW : ∀ (i j : Q) (a : i ⟶ j) (w : V i), w ∈ W i → x i j a w = 0)
      (i j : Q) (a : i ⟶ j) (v : V i), x i j a v = x i j a ((ψ i).symm (0, (ψ i v).2)) := by
    intro x hxW i j a v
    conv_lhs => rw [show v = (ψ i).symm ((ψ i v).1, 0) + (ψ i).symm (0, (ψ i v).2) by
      apply (ψ i).injective
      rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; ext <;> simp]
    rw [map_add, hxW i j a _ ((subspaceProdSplitEquiv_mem_iff (W i) (he i)
      (Module.finrank_fin_fun (R := Fq) (n := d i)) _).mpr
      (by change (ψ i ((ψ i).symm ((ψ i v).1, 0))).2 = 0; rw [LinearEquiv.apply_symm_apply])),
      zero_add]
  have hnil : ∀ (x : TauCeti.dimensionRepSpace Fq Q d)
      (topMap : ∀ i j : Q, (i ⟶ j) → (U i →ₗ[Fq] E j))
      (botRep : TauCeti.dimensionRepSpace Fq Q (d - e)),
      (∀ i j a (v : V i), ψ j (x i j a v) = (topMap i j a (ψ i v).2, botRep i j a (ψ i v).2)) →
      (x.IsNilpotent ↔ botRep.IsNilpotent) := by
    intro x topMap botRep hx; refine forall₂_congr fun i p ↦ imp_congr_right fun hp ↦ ?_
    obtain ⟨B, hB⟩ := evalPath_split_aux ψ x topMap botRep hx p hp
    rw [← TauCeti.RepSpace.isNilpotent_conj_linearEquiv (ψ i) (x.evalPath p),
      show (ψ i).toLinearMap.comp ((x.evalPath p).comp (ψ i).symm.toLinearMap) =
        (B.prod (botRep.evalPath p)).comp (LinearMap.snd Fq (E i) (U i)) from
        LinearMap.ext fun ⟨z, u⟩ ↦ by simpa [LinearMap.comp_apply] using hB ((ψ i).symm (z, u))]
    exact isNilpotent_prodUpper B (botRep.evalPath p)
  exact
    { toFun := fun ⟨x, hxNil, hxW⟩ ↦ ⟨toTop x, ⟨toBot x, (hnil x (toTop x) (toBot x)
        fun i j a v ↦ by dsimp [toTop, toBot]; rw [hx_snd x hxW i j a v]; rfl).mp hxNil⟩⟩
      invFun := fun ⟨topMap, ⟨botRep, hbotNil⟩⟩ ↦ ⟨ofPair topMap botRep,
        (hnil (ofPair topMap botRep) topMap botRep (hof topMap botRep)).mpr hbotNil,
        fun i j a w hw ↦ (ψ j).injective (by
          rw [hof, (subspaceProdSplitEquiv_mem_iff (W i) _ _ w).mp hw,
            map_zero, map_zero, map_zero]; rfl)⟩
      left_inv := fun ⟨x, hxNil, hxW⟩ ↦ Subtype.ext (TauCeti.RepSpace.ext fun i j a ↦
        LinearMap.ext fun v ↦ (ψ j).injective (by
          rw [hof]; dsimp [toTop, toBot]; rw [hx_snd x hxW i j a v]; rfl))
      right_inv := fun ⟨topMap, ⟨botRep, hbotNil⟩⟩ ↦ Prod.ext
        (funext fun i ↦ funext fun j ↦ funext fun a ↦ LinearMap.ext fun u ↦ by
          dsimp [toTop, ofPair]; rw [LinearMap.inr_apply, (ψ j).apply_symm_apply]
          exact congrArg (fun p : E i × U i ↦ topMap i j a p.2)
            ((ψ i).apply_symm_apply ((0 : E i), (u : U i))))
        (Subtype.ext (TauCeti.RepSpace.ext fun i j a ↦ LinearMap.ext fun u ↦ by
          dsimp [toBot, ofPair]; rw [LinearMap.inr_apply, (ψ j).apply_symm_apply]
          exact congrArg (fun p : E i × U i ↦ botRep i j a p.2)
            ((ψ i).apply_symm_apply ((0 : E i), (u : U i))))) }

private lemma card_arrowHom_eq_pow (Fq Q : Type*) [Field Fq] [Fintype Fq]
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [∀ a b : Q, DecidableEq (a ⟶ b)] (d e : Q → ℕ)
    [∀ i j : Q, Fintype ((Fin (d i - e i) → Fq) →ₗ[Fq] (Fin (e j) → Fq))] :
    Fintype.card
        (∀ i j : Q, (i ⟶ j) → ((Fin (d i - e i) → Fq) →ₗ[Fq] (Fin (e j) → Fq))) =
      Fintype.card Fq ^
        (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) := by
  rw [Fintype.card_pi]
  have h1 : ∀ i : Q,
      Fintype.card (∀ j : Q, (i ⟶ j) → ((Fin (d i - e i) → Fq) →ₗ[Fq] (Fin (e j) → Fq))) =
        ∏ j : Q, Fintype.card Fq ^ (Fintype.card (i ⟶ j) * ((d i - e i) * e j)) := by
    intro i; rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_fun, Module.card_eq_pow_finrank (K := Fq)
      (V := (Fin (d i - e i) → Fq) →ₗ[Fq] (Fin (e j) → Fq)),
      Module.finrank_linearMap Fq Fq, Module.finrank_fin_fun (R := Fq) (n := d i - e i),
      Module.finrank_fin_fun (R := Fq) (n := e j), ← pow_mul, mul_comm]
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]

private lemma sum_submodules_le_alternating {Fq V : Type*} [Field Fq] [Fintype Fq]
    [AddCommGroup V] [Module Fq V] [Fintype V] (S : Submodule Fq V)
    [DecidablePred fun U : Submodule Fq V ↦ U ≤ S] :
    (∑ U ∈ Finset.univ.filter (· ≤ S),
      (-1 : ℤ) ^ Module.finrank Fq U *
        (Fintype.card Fq : ℤ) ^ (Module.finrank Fq U).choose 2) =
      if Module.finrank Fq S = 0 then 1 else 0 := by
  classical
  let q : ℤ := Fintype.card Fq
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun U : Submodule Fq V ↦ Module.finrank Fq U)
    (t := Finset.range (Module.finrank Fq S + 1)) (fun U hU ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Submodule.finrank_mono (Finset.mem_filter.mp hU).2)))]
  have hterm : ∀ k ∈ Finset.range (Module.finrank Fq S + 1),
      (∑ U ∈ (Finset.univ.filter (· ≤ S)).filter
          (fun U : Submodule Fq V ↦ Module.finrank Fq U = k),
        (-1 : ℤ) ^ Module.finrank Fq U * q ^ (Module.finrank Fq U).choose 2) =
        (-1 : ℤ) ^ k * q ^ k.choose 2 *
          (qBinom (Fintype.card Fq) (Module.finrank Fq S) k : ℤ) := by
    intro k _
    rw [Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2],
      Finset.sum_const, nsmul_eq_mul, show ((Finset.univ.filter (· ≤ S)).filter
        (fun U : Submodule Fq V ↦ Module.finrank Fq U = k)).card =
        qBinom (Fintype.card Fq) (Module.finrank Fq S) k by
        rw [show (Finset.univ.filter (· ≤ S)).filter
            (fun U : Submodule Fq V ↦ Module.finrank Fq U = k) =
            Finset.univ.filter (fun U : Submodule Fq V ↦ U ≤ S ∧ Module.finrank Fq U = k) by
          ext U; simp]
        exact Submodule.card_le_and_finrank_eq S k, mul_comm,
      show ((qBinom (Fintype.card Fq) (Module.finrank Fq S) k : ℕ) : ℤ) =
        qBinom (Fintype.card Fq : ℤ) (Module.finrank Fq S) k by
        simpa using RingHom.map_qBinom (Nat.castRingHom ℤ)
          (Fintype.card Fq) (Module.finrank Fq S) k]
  rw [Finset.sum_congr rfl hterm, qBinom_alternating_sum q (Module.finrank Fq S)]

private noncomputable local instance instFintypeRepSpace {k Q : Type*} [CommRing k] [Quiver Q]
    {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] [∀ i, Finite (V i)] :
    Fintype (TauCeti.RepSpace k Q V) := by
  classical
  let _ : ∀ i j : Q, Finite (V i →ₗ[k] V j) :=
    fun i j ↦ Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact @Fintype.ofFinite _ (Finite.of_injective
    (fun (x : TauCeti.RepSpace k Q V) (i j : Q) (a : i ⟶ j) ↦ x i j a)
    (fun _ _ h ↦ TauCeti.RepSpace.ext fun i j a ↦ congrFun (congrFun (congrFun h i) j) a))

private noncomputable local instance instFintypeIsNilpotent {k Q : Type*} [CommRing k] [Quiver Q]
    {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [Finite (TauCeti.RepSpace k Q V)] :
    Fintype { x : TauCeti.RepSpace k Q V // x.IsNilpotent } := Fintype.ofFinite _

private lemma sum_annihilating_submodules_eq_zero (Fq Q : Type*) [Field Fq] [Fintype Fq]
    [Quiver Q] [Fintype Q] {d : Q → ℕ} (hd : d ≠ 0)
    (x : { x : TauCeti.dimensionRepSpace Fq Q d // x.IsNilpotent })
    [Fintype (∀ i : Q, Submodule Fq (Fin (d i) → Fq))]
    [∀ W : (∀ i : Q, Submodule Fq (Fin (d i) → Fq)),
      Decidable (∀ (i j : Q) (a : i ⟶ j) (w : Fin (d i) → Fq), w ∈ W i → x.val i j a w = 0)] :
    (∑ W : (∀ i : Q, Submodule Fq (Fin (d i) → Fq)),
      if ∀ (i j : Q) (a : i ⟶ j) (w : Fin (d i) → Fq), w ∈ W i → x.val i j a w = 0 then
        ∏ i : Q, (-1 : ℤ) ^ Module.finrank Fq (W i) *
          (Fintype.card Fq : ℤ) ^ (Module.finrank Fq (W i)).choose 2
      else 0) = 0 := by
  classical
  let V : Q → Type _ := fun i ↦ Fin (d i) → Fq; let q : ℤ := Fintype.card Fq
  let S : ∀ i : Q, Submodule Fq (V i) :=
    fun i ↦ ⨅ (j : Q) (a : i ⟶ j), LinearMap.ker (x.val i j a)
  have hann_iff : ∀ W : (∀ i : Q, Submodule Fq (V i)),
      (∀ (i j : Q) (a : i ⟶ j) (w : V i), w ∈ W i → x.val i j a w = 0) ↔ ∀ i : Q, W i ≤ S i :=
    fun W ↦ ⟨fun h i ↦ le_iInf fun j ↦ le_iInf fun a w hw ↦ h i j a w hw,
      fun h i j a w hw ↦ (le_iInf_iff.mp (le_iInf_iff.mp (h i) j) a) hw⟩
  have hprod_eq : ∀ W : (∀ i : Q, Submodule Fq (V i)),
      (if ∀ (i j : Q) (a : i ⟶ j) (w : V i), w ∈ W i → x.val i j a w = 0 then
        ∏ i : Q, (-1 : ℤ) ^ Module.finrank Fq (W i) * q ^ (Module.finrank Fq (W i)).choose 2
      else 0) = ∏ i : Q, if W i ≤ S i then
        (-1 : ℤ) ^ Module.finrank Fq (W i) * q ^ (Module.finrank Fq (W i)).choose 2 else 0 := by
    intro W; by_cases hW : ∀ (i j : Q) (a : i ⟶ j) (w : V i), w ∈ W i → x.val i j a w = 0
    · rw [ite_eq_left hW]
      exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left ((hann_iff W).mp hW i)).symm
    · rw [ite_eq_right hW]
      have hW' : ¬ ∀ i : Q, W i ≤ S i := mt (hann_iff W).mpr hW
      push Not at hW'; obtain ⟨i₀, hi₀⟩ := hW'
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm
  rw [Finset.sum_congr rfl fun W _ ↦ hprod_eq W,
    show (∑ W : (∀ i : Q, Submodule Fq (V i)), ∏ i : Q, if W i ≤ S i then
        (-1 : ℤ) ^ Module.finrank Fq (W i) * q ^ (Module.finrank Fq (W i)).choose 2 else 0) =
      ∏ i : Q, ∑ U : Submodule Fq (V i), if U ≤ S i then
        (-1 : ℤ) ^ Module.finrank Fq U * q ^ (Module.finrank Fq U).choose 2 else 0 by
      convert (Fintype.prod_sum (fun (i : Q) (U : Submodule Fq (V i)) ↦ if U ≤ S i then
        (-1 : ℤ) ^ Module.finrank Fq U * q ^ (Module.finrank Fq U).choose 2 else 0)).symm]
  have hnt_V : ∃ i : Q, Nontrivial (V i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd
    exact ⟨i₀, ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hi₀⟩ (1 : Fq), 0, fun h ↦ by
      have h0 := congrFun h ⟨0, Nat.pos_of_ne_zero hi₀⟩
      rw [Pi.single_eq_same, Pi.zero_apply] at h0; exact one_ne_zero h0⟩⟩
  obtain ⟨v, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (TauCeti.RepSpace.arrowSocle_ne_bot_of_isNilpotent x.val x.property hnt_V)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne.2
  have hS_pos : 0 < Module.finrank Fq (S i₀) := Nat.pos_of_ne_zero fun h0 ↦ by
    have hvS' : v i₀ ∈ (⊥ : Submodule Fq (V i₀)) := Submodule.finrank_eq_zero.mp h0 ▸
      (by simp only [S, Submodule.mem_iInf, LinearMap.mem_ker]
          exact fun j a ↦ (TauCeti.RepSpace.mem_arrowSocle_iff x.val v).mp hv_ne.1 i₀ j a)
    rw [Submodule.mem_bot] at hvS'; exact hi₀ hvS'
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [← Finset.sum_filter, sum_submodules_le_alternating (S i₀),
    ite_eq_right (Nat.ne_of_gt hS_pos)]

private lemma card_nilpotentRepSpace_step (Fq Q : Type*) [Field Fq] [Fintype Fq]
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {d : Q → ℕ} (hd : d ≠ 0) :
    (∑ e ∈ Fintype.piFinset fun i : Q ↦ Finset.Iic (d i),
      (-1 : ℤ) ^ (∑ i : Q, e i) *
        (Fintype.card Fq : ℤ) ^
          ((∑ i : Q, (e i).choose 2) +
            ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
        (∏ i : Q, (qBinom (Fintype.card Fq) (d i) (e i) : ℤ)) *
        (Fintype.card { y : TauCeti.dimensionRepSpace Fq Q (d - e) // y.IsNilpotent } : ℤ)) =
      0 := by
  classical
  let V : Q → Type _ := fun i ↦ Fin (d i) → Fq; let q : ℤ := Fintype.card Fq
  let ann : { x : TauCeti.dimensionRepSpace Fq Q d // x.IsNilpotent } →
      (∀ i : Q, Submodule Fq (V i)) → Prop :=
    fun x W ↦ ∀ (i j : Q) (a : i ⟶ j) (w : V i), w ∈ W i → x.val i j a w = 0
  let weight : (∀ i : Q, Submodule Fq (V i)) → ℤ := fun W ↦
    ∏ i : Q, (-1 : ℤ) ^ Module.finrank Fq (W i) * q ^ (Module.finrank Fq (W i)).choose 2
  let box := Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)
  have hswap : (∑ W : (∀ i : Q, Submodule Fq (V i)),
      weight W * ((Finset.univ.filter fun x ↦ ann x W).card : ℤ)) = 0 := by
    have h0 : (∑ x : { x : TauCeti.dimensionRepSpace Fq Q d // x.IsNilpotent },
        ∑ W : (∀ i : Q, Submodule Fq (V i)), if ann x W then weight W else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ sum_annihilating_submodules_eq_zero Fq Q hd x
    rw [Finset.sum_comm] at h0
    refine Eq.trans (Finset.sum_congr rfl fun W _ ↦ ?_) h0
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun W : ∀ i : Q, Submodule Fq (V i) ↦
      fun i ↦ Module.finrank Fq (W i)) (t := box) (fun W _ ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Iic.mpr (by simpa [V] using Submodule.finrank_le (W i)))] at hswap
  refine Eq.trans (Finset.sum_congr rfl fun e _ ↦ ?_) hswap
  have hW_term : ∀ W ∈ Finset.univ.filter (fun W : (∀ i : Q, Submodule Fq (V i)) ↦
      (fun i ↦ Module.finrank Fq (W i)) = e),
      weight W * ((Finset.univ.filter fun x ↦ ann x W).card : ℤ) =
        (-1 : ℤ) ^ (∑ i : Q, e i) * q ^ ((∑ i : Q, (e i).choose 2) +
            ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
          (Fintype.card { y : TauCeti.dimensionRepSpace Fq Q (d - e) // y.IsNilpotent } : ℤ) := by
    intro W hW
    have hWe : ∀ i : Q, Module.finrank Fq (W i) = e i := congrFun (Finset.mem_filter.mp hW).2
    rw [show weight W = (-1 : ℤ) ^ (∑ i : Q, e i) * q ^ (∑ i : Q, (e i).choose 2) by
        dsimp [weight]; simp_rw [hWe, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum],
      show (Finset.univ.filter fun x ↦ ann x W).card =
        Fintype.card Fq ^ (∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
          Fintype.card { y : TauCeti.dimensionRepSpace Fq Q (d - e) // y.IsNilpotent } by
        rw [← Fintype.card_coe]
        let _ : ∀ i j : Q, Fintype ((Fin (d i - e i) → Fq) →ₗ[Fq] (Fin (e j) → Fq)) :=
          fun i j ↦ Fintype.ofEquiv (Matrix (Fin (e j)) (Fin (d i - e i)) Fq)
            LinearMap.toMatrix'.symm.toEquiv
        let eqv1 : (Finset.univ.filter fun x ↦ ann x W) ≃
            { x : TauCeti.dimensionRepSpace Fq Q d //
              x.IsNilpotent ∧ ∀ (i j : Q) (a : i ⟶ j) (w : V i), w ∈ W i → x i j a w = 0 } :=
          { toFun := fun x ↦ ⟨x.val.val, x.val.property, (Finset.mem_filter.mp x.property).2⟩
            invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                x.property.2⟩⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        rw [Fintype.card_congr (eqv1.trans (repSpaceAnnihilatingSplitEquiv d e W hWe)),
          Fintype.card_prod, card_arrowHom_eq_pow]]
    push_cast; rw [pow_add]; ring
  rw [Finset.sum_congr rfl hW_term, Finset.sum_const, nsmul_eq_mul,
    show ((Finset.univ.filter (fun W : (∀ i : Q, Submodule Fq (V i)) ↦
        (fun i ↦ Module.finrank Fq (W i)) = e)).card : ℤ) =
        ∏ i : Q, (qBinom (Fintype.card Fq) (d i) (e i) : ℤ) by
      let eqvW : (Finset.univ.filter (fun W : (∀ i : Q, Submodule Fq (V i)) ↦
          (fun i ↦ Module.finrank Fq (W i)) = e)) ≃
          ∀ i : Q, { U : Submodule Fq (V i) // Module.finrank Fq U = e i } :=
        { toFun := fun W i ↦ ⟨W.val i, congrFun (Finset.mem_filter.mp W.property).2 i⟩
          invFun := fun f ↦ ⟨fun i ↦ (f i).val,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ (f i).property⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe, Fintype.card_congr eqvW, Fintype.card_pi, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.card_subtype, Submodule.card_finrank_eq (e i),
        Module.finrank_fin_fun (R := Fq) (n := d i)]
      simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card Fq) (d i) (e i)]
  ring

private lemma card_nilpotentRepSpace_aux (Fq Q : Type*) [Field Fq] [Fintype Fq]
    [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (n : ℕ) (d : Q → ℕ) (hd_sum : (∑ i : Q, d i) = n) :
    ((Fintype.card { x : TauCeti.dimensionRepSpace Fq Q d // x.IsNilpotent } : ℕ) : ℤ) =
      (nullconeCountingPoly Q d).eval (Fintype.card Fq : ℤ) := by
  classical
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hd : d = 0
    · subst hd; rw [nullconeCountingPoly_zero, Polynomial.eval_one]
      let eqvU : { x : TauCeti.dimensionRepSpace Fq Q 0 // x.IsNilpotent } ≃ Unit :=
        { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, TauCeti.RepSpace.isNilpotent_zero⟩,
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (TauCeti.RepSpace.ext fun _ _ _ ↦
            LinearMap.ext fun _ ↦ funext fun k ↦ Fin.elim0 k), right_inv := fun () ↦ rfl }
      rw [Fintype.card_congr eqvU, Fintype.card_unit, Nat.cast_one]
    · let box := Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)
      let coeff : (Q → ℕ) → ℤ := fun e ↦ (-1 : ℤ) ^ (∑ i : Q, e i) *
        (Fintype.card Fq : ℤ) ^ ((∑ i : Q, (e i).choose 2) +
          ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
        (∏ i : Q, (qBinom (Fintype.card Fq) (d i) (e i) : ℤ))
      have hM : (∑ e ∈ box, coeff e *
          (Fintype.card { y : TauCeti.dimensionRepSpace Fq Q (d - e) // y.IsNilpotent } : ℤ)) =
          0 := card_nilpotentRepSpace_step Fq Q hd
      have hN : (∑ e ∈ box, coeff e *
          (nullconeCountingPoly Q (d - e)).eval (Fintype.card Fq : ℤ)) = 0 :=
        eval_nullconeCountingPoly_recurrence Q hd (Fintype.card Fq : ℤ)
      rw [← Finset.add_sum_erase box _ ((Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_Iic.mpr (Nat.zero_le (d i))) : (0 : Q → ℕ) ∈ box),
        show coeff 0 = 1 by simp [coeff], one_mul,
        show d - 0 = d from funext fun i ↦ Nat.sub_zero (d i)] at hM hN
      rw [Finset.sum_congr rfl fun e he ↦ by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Finset.mem_erase.mp he).1
        rw [ih (∑ i : Q, (d - e) i) (by
          rw [← hd_sum]; refine Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le (d i) (e i))
            ⟨i₀, Finset.mem_univ i₀, Nat.sub_lt (Nat.pos_of_ne_zero (fun h0 ↦ hi₀
              (Nat.eq_zero_of_le_zero (h0 ▸ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp
                (Finset.mem_of_mem_erase he) i₀))))) (Nat.pos_of_ne_zero hi₀)⟩) (d - e) rfl]]
        at hM
      linarith

/-- **Finite-Field Point Count of the Quiver Nullcone**: over any finite field `Fq`, the number
of nilpotent representations in `TauCeti.dimensionRepSpace Fq Q d` equals the evaluation of
`Quiver.nullconeCountingPoly Q d` at `Fintype.card Fq`. -/
theorem card_nilpotentRepSpace_eq_eval_nullconeCountingPoly
    (Fq : Type*) (Q : Type*) [Field Fq] [Fintype Fq]
    [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    ((Nat.card { x : TauCeti.dimensionRepSpace Fq Q d // x.IsNilpotent } : ℕ) : ℤ) =
      (nullconeCountingPoly Q d).eval (Fintype.card Fq : ℤ) := by
  rw [Nat.card_eq_fintype_card]
  exact card_nilpotentRepSpace_aux Fq Q (∑ i : Q, d i) d rfl

/-- Gauge-group volume factor
$[G_d](X) = (-1)^{\sum_i d_i} X^{\sum_i \binom{d_i}{2}} \prod_{i \in Q_0} (X)_{d_i}$
in `LaurentSeries ℚ`. -/
noncomputable def gaugeGroupLaurentSeries (Q : Type*) [Fintype Q] (d : Q → ℕ) :
    LaurentSeries ℚ :=
  (-1 : LaurentSeries ℚ) ^ (∑ i : Q, d i) *
    HahnSeries.single (∑ i : Q, ((d i).choose 2 : ℤ)) (1 : ℚ) *
    ∏ i : Q,
      TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) (d i)

/-- Image of `Quiver.nullconeCountingPoly Q d` in `LaurentSeries ℚ` under $X \mapsto X$. -/
noncomputable def nullconeLaurentSeries (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) : LaurentSeries ℚ :=
  Polynomial.eval₂ (Int.castRingHom (LaurentSeries ℚ))
    (HahnSeries.single (1 : ℤ) (1 : ℚ)) (nullconeCountingPoly Q d)

private lemma single_zero_one_laurent : HahnSeries.single (0 : ℤ) (1 : ℚ) = 1 := by
  ext k; by_cases hk : k = 0 <;> simp [hk]

private lemma qPochhammer_ne_zero (n : ℕ) :
    TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
      (HahnSeries.single (1 : ℤ) (1 : ℚ)) n ≠ 0 := by
  rw [TauCeti.qPochhammer_self, Finset.prod_ne_zero_iff]; intro r _ h
  have hpow : (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (r + 1) =
      HahnSeries.single (r + 1 : ℤ) (1 : ℚ) := by
    simp [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; ring]
  rw [hpow] at h
  have h0 := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h
  rw [HahnSeries.coeff_sub, ← single_zero_one_laurent, HahnSeries.coeff_single_same,
    HahnSeries.coeff_single_of_ne (by omega)] at h0
  norm_num at h0

private lemma qBinom_mul_qPochhammer (n k : ℕ) (hk : k ≤ n) :
    qBinom (HahnSeries.single (1 : ℤ) (1 : ℚ)) n k *
        (TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
            (HahnSeries.single (1 : ℤ) (1 : ℚ)) k *
          TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
            (HahnSeries.single (1 : ℤ) (1 : ℚ)) (n - k)) =
      TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) n := by
  let qX : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  change qBinom qX n k *
      (TauCeti.qPochhammer qX qX k * TauCeti.qPochhammer qX qX (n - k)) =
    TauCeti.qPochhammer qX qX n
  have hsucc : ∀ m : ℕ,
      TauCeti.qPochhammer qX qX (m + 1) =
        TauCeti.qPochhammer qX qX m * (1 - qX ^ (m + 1)) := fun m ↦ by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  induction k with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ k ih =>
    have hstep : qBinom qX n (k + 1) * (1 - qX ^ (k + 1)) = qBinom qX n k * (1 - qX ^ (n - k)) := by
      have hring := qBinom_mul_pow_sub_one_ring qX n k
      calc qBinom qX n (k + 1) * (1 - qX ^ (k + 1))
          = - (qBinom qX n (k + 1) * (qX ^ (k + 1) - 1)) := by ring
        _ = - (qBinom qX n k * (qX ^ (n - k) - 1)) := by rw [hring]
        _ = qBinom qX n k * (1 - qX ^ (n - k)) := by ring
    rw [hsucc k, show qBinom qX n (k + 1) *
        (TauCeti.qPochhammer qX qX k * (1 - qX ^ (k + 1)) *
          TauCeti.qPochhammer qX qX (n - (k + 1))) =
      (qBinom qX n (k + 1) * (1 - qX ^ (k + 1))) *
        (TauCeti.qPochhammer qX qX k * TauCeti.qPochhammer qX qX (n - (k + 1))) by
      ring, hstep, show qBinom qX n k * (1 - qX ^ (n - k)) *
        (TauCeti.qPochhammer qX qX k * TauCeti.qPochhammer qX qX (n - (k + 1))) =
      qBinom qX n k * (TauCeti.qPochhammer qX qX k *
        (TauCeti.qPochhammer qX qX (n - (k + 1)) * (1 - qX ^ (n - k)))) by ring,
      show n - k = n - (k + 1) + 1 by omega, ← hsucc (n - (k + 1)),
      show n - (k + 1) + 1 = n - k by omega]
    exact ih (Nat.le_of_succ_le hk)

private lemma gaugeGroupLaurentSeries_ne_zero (Q : Type*) [Fintype Q] (d : Q → ℕ) :
    gaugeGroupLaurentSeries Q d ≠ 0 := by
  dsimp [gaugeGroupLaurentSeries]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (HahnSeries.single_ne_zero one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qPochhammer_ne_zero (d i))

private lemma laurent_euler_exponent_eq (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {d e : Q → ℕ} (hle : ∀ i : Q, e i ≤ d i) :
    (-TauCeti.eulerForm Q (fun i ↦ ((d - e) i : ℤ)) (fun i ↦ (e i : ℤ))) +
        (∑ i : Q, ((d i).choose 2 : ℤ)) =
      (∑ i : Q, (((d - e) i).choose 2 : ℤ)) +
        (((∑ i : Q, (e i).choose 2) +
          ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j) : ℕ) : ℤ) := by
  rw [TauCeti.eulerForm_eq_sum_card]
  have hpt : ∀ i : Q, ((d i).choose 2 : ℤ) =
      (((d - e) i).choose 2 : ℤ) + ((e i).choose 2 : ℤ) + ((d - e) i : ℤ) * (e i : ℤ) :=
    fun i ↦ by
      conv_lhs => rw [(Nat.sub_add_cancel (hle i)).symm, choose_two_add]
      simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_mul]
  simp_rw [hpt, Finset.sum_add_distrib, Pi.sub_apply]; push_cast; ring

private lemma nullconeLaurent_mul_gaugeGroup (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {d e : Q → ℕ} (hle : ∀ i : Q, e i ≤ d i) :
    ((nullconeLaurentSeries Q (d - e) / gaugeGroupLaurentSeries Q (d - e)) *
      (∏ i : Q, TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) (e i))⁻¹ *
      HahnSeries.single
        (-TauCeti.eulerForm Q (fun i ↦ ((d - e) i : ℤ)) (fun i ↦ (e i : ℤ))) (1 : ℚ)) *
      gaugeGroupLaurentSeries Q d =
      (-1 : LaurentSeries ℚ) ^ (∑ i : Q, e i) *
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^
          ((∑ i : Q, (e i).choose 2) +
            ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
        (∏ i : Q, qBinom (HahnSeries.single (1 : ℤ) (1 : ℚ)) (d i) (e i)) *
        nullconeLaurentSeries Q (d - e) := by
  let qX : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  let expE : ℕ := (∑ i : Q, (e i).choose 2) +
    ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)
  let Sneg := HahnSeries.single
    (-TauCeti.eulerForm Q (fun i ↦ ((d - e) i : ℤ)) (fun i ↦ (e i : ℤ))) (1 : ℚ)
  let Spos := HahnSeries.single
    (TauCeti.eulerForm Q (fun i ↦ ((d - e) i : ℤ)) (fun i ↦ (e i : ℤ))) (1 : ℚ)
  have hS1 : Sneg * Spos = 1 := by
    dsimp [Sneg, Spos]
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, single_zero_one_laurent]
  have hd_sum : (∑ i : Q, d i) = (∑ i : Q, e i) + (∑ i : Q, (d - e) i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Nat.add_sub_of_le (hle i)).symm
  have hpoch : (∏ i : Q, TauCeti.qPochhammer qX qX (d i)) =
      (∏ i : Q, qBinom qX (d i) (e i)) *
        ((∏ i : Q, TauCeti.qPochhammer qX qX ((d - e) i)) *
          (∏ i : Q, TauCeti.qPochhammer qX qX (e i))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change TauCeti.qPochhammer qX qX (d i) =
      qBinom qX (d i) (e i) *
        (TauCeti.qPochhammer qX qX (d i - e i) * TauCeti.qPochhammer qX qX (e i))
    rw [mul_comm (TauCeti.qPochhammer qX qX (d i - e i))]
    exact (qBinom_mul_qPochhammer (d i) (e i) (hle i)).symm
  have hXexp' : HahnSeries.single (∑ i : Q, ((d i).choose 2 : ℤ)) (1 : ℚ) =
      Spos * (HahnSeries.single (∑ i : Q, (((d - e) i).choose 2 : ℤ)) (1 : ℚ) * qX ^ expE) := by
    rw [show qX ^ expE = HahnSeries.single (expE : ℤ) (1 : ℚ) by simp [qX, expE],
      HahnSeries.single_mul_single, ← laurent_euler_exponent_eq Q hle, ← mul_one (1 : ℚ),
      ← HahnSeries.single_mul_single, mul_one]
    change _ = Spos * (Sneg * HahnSeries.single (∑ i : Q, ((d i).choose 2 : ℤ)) (1 : ℚ))
    rw [← mul_assoc, mul_comm Spos Sneg, hS1, one_mul]
  have hG : gaugeGroupLaurentSeries Q d =
      gaugeGroupLaurentSeries Q (d - e) * (∏ i : Q, TauCeti.qPochhammer qX qX (e i)) * Spos *
        ((-1 : LaurentSeries ℚ) ^ (∑ i : Q, e i) * qX ^ expE * ∏ i : Q, qBinom qX (d i) (e i)) := by
    conv_lhs => dsimp [gaugeGroupLaurentSeries]; rw [hd_sum, pow_add, hXexp', hpoch]
    dsimp [gaugeGroupLaurentSeries]; ring
  rw [hG, show ((nullconeLaurentSeries Q (d - e) / gaugeGroupLaurentSeries Q (d - e)) *
      (∏ i : Q, TauCeti.qPochhammer qX qX (e i))⁻¹ * Sneg) *
      (gaugeGroupLaurentSeries Q (d - e) * (∏ i : Q, TauCeti.qPochhammer qX qX (e i)) * Spos *
        ((-1 : LaurentSeries ℚ) ^ (∑ i : Q, e i) * qX ^ expE * ∏ i : Q, qBinom qX (d i) (e i))) =
      (nullconeLaurentSeries Q (d - e) / gaugeGroupLaurentSeries Q (d - e) *
        gaugeGroupLaurentSeries Q (d - e)) *
        ((∏ i : Q, TauCeti.qPochhammer qX qX (e i))⁻¹ *
          (∏ i : Q, TauCeti.qPochhammer qX qX (e i))) * (Sneg * Spos) *
        ((-1 : LaurentSeries ℚ) ^ (∑ i : Q, e i) * qX ^ expE *
          ∏ i : Q, qBinom qX (d i) (e i)) by ring,
    div_mul_cancel₀ _ (gaugeGroupLaurentSeries_ne_zero Q (d - e)),
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qPochhammer_ne_zero (e i)),
    hS1, mul_one, mul_one, mul_comm]

/-- **Euler-Twisted Inverse Identity in `LaurentSeries ℚ`**: in the formal Laurent series ring
$\mathbb{Q}\llparenthesis X \rrparenthesis$, the Euler-twisted product of
$n_c(X) / [G_c](X)$ with $\prod_{i \in Q_0} (X)_{e_i}^{-1}$ equals $1$ at $d = 0$ and $0$ for
every nonzero dimension vector $d \neq 0$. -/
theorem nullconeCountingPoly_twisted_inverse
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (d : Q → ℕ) :
    (∑ e ∈ Fintype.piFinset (fun i : Q ↦ Finset.Iic (d i)),
      (nullconeLaurentSeries Q (d - e) / gaugeGroupLaurentSeries Q (d - e)) *
        (∏ i : Q, TauCeti.qPochhammer (HahnSeries.single (1 : ℤ) (1 : ℚ))
          (HahnSeries.single (1 : ℤ) (1 : ℚ)) (e i))⁻¹ *
        HahnSeries.single
          (-TauCeti.eulerForm Q (fun i ↦ ((d - e) i : ℤ)) (fun i ↦ (e i : ℤ)))
          (1 : ℚ)) =
      if d = 0 then 1 else 0 := by
  let qX : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  let box := Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)
  let g : (Q → ℕ) → LaurentSeries ℚ := fun e ↦
    (nullconeLaurentSeries Q (d - e) / gaugeGroupLaurentSeries Q (d - e)) *
      (∏ i : Q, TauCeti.qPochhammer qX qX (e i))⁻¹ * HahnSeries.single
        (-TauCeti.eulerForm Q (fun i ↦ ((d - e) i : ℤ)) (fun i ↦ (e i : ℤ))) (1 : ℚ)
  change (∑ e ∈ box, g e) = if d = 0 then 1 else 0
  suffices hmul : (∑ e ∈ box, g e) * gaugeGroupLaurentSeries Q d =
      (if d = 0 then 1 else 0) * gaugeGroupLaurentSeries Q d from
    mul_right_cancel₀ (gaugeGroupLaurentSeries_ne_zero Q d) hmul
  rw [Finset.sum_mul, Finset.sum_congr rfl fun e he ↦
    show g e * gaugeGroupLaurentSeries Q d =
      (-1 : LaurentSeries ℚ) ^ (∑ i : Q, e i) *
        qX ^ ((∑ i : Q, (e i).choose 2) +
          ∑ i : Q, ∑ j : Q, Fintype.card (i ⟶ j) * ((d i - e i) * e j)) *
        (∏ i : Q, qBinom qX (d i) (e i)) * nullconeLaurentSeries Q (d - e) from
      nullconeLaurent_mul_gaugeGroup Q (fun i ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp he i))]
  by_cases hd : d = 0
  · subst hd; rw [ite_eq_left rfl, one_mul, show (Fintype.piFinset fun i : Q ↦
        Finset.Iic ((0 : Q → ℕ) i)) = {0} by
        ext e; simp only [Fintype.mem_piFinset, Finset.mem_Iic, Pi.zero_apply, Nat.le_zero,
          Finset.mem_singleton]; exact ⟨fun h ↦ funext h, fun h i ↦ h ▸ rfl⟩,
      Finset.sum_singleton]
    simp [nullconeLaurentSeries, gaugeGroupLaurentSeries, TauCeti.qPochhammer_zero,
      show (0 : Q → ℕ) - 0 = 0 from funext fun _ ↦ Nat.sub_zero 0]
  · rw [ite_eq_right hd, zero_mul]
    let φ : Polynomial ℤ →+* LaurentSeries ℚ :=
      Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℚ)) qX
    have hmap := congrArg φ (nullconeCountingPoly_recurrence Q hd)
    have hX : φ Polynomial.X = qX := by simp [φ]
    simp only [φ, map_zero, map_sum, map_mul, map_prod, map_pow, map_neg, map_one, hX,
      RingHom.map_qBinom] at hmap
    exact hmap

end Quiver

/-! ### Concrete witnesses -/

namespace Quiver

/-- Strictly upper-triangular $2 \times 2$ nilpotent matrix representation on
`TauCeti.Quiver.OneLoop` over `ℚ`. -/
def oneLoopNilpotentWitness :
    TauCeti.dimensionRepSpace ℚ TauCeti.Quiver.OneLoop (fun _ ↦ 2) :=
  fun _ _ _ ↦ Matrix.toLin' !![0, (1 : ℚ); 0, 0]

private lemma evalPath_oneLoopNilpotentWitness :
    ∀ (p : _root_.Quiver.Path TauCeti.Quiver.OneLoop.vertex TauCeti.Quiver.OneLoop.vertex),
      oneLoopNilpotentWitness.evalPath p =
        (Matrix.toLin' !![0, (1 : ℚ); 0, 0]) ^ p.length := by
  intro p
  suffices h : ∀ (v : TauCeti.Quiver.OneLoop)
      (p : _root_.Quiver.Path TauCeti.Quiver.OneLoop.vertex v),
      oneLoopNilpotentWitness.evalPath p =
        (Matrix.toLin' !![0, (1 : ℚ); 0, 0]) ^ p.length from h _ p
  intro v p; induction p with
  | nil => simp [TauCeti.RepSpace.evalPath_nil]; rfl
  | @cons m l q a ih =>
    rw [TauCeti.RepSpace.evalPath_cons, ih, _root_.Quiver.Path.length_cons, pow_succ']; rfl

/-- `oneLoopNilpotentWitness` is nilpotent (`IsNilpotent`). -/
theorem isNilpotent_oneLoopNilpotentWitness : oneLoopNilpotentWitness.IsNilpotent := by
  intro i p hp; cases i; rw [evalPath_oneLoopNilpotentWitness p]
  have hsq : (Matrix.toLin' !![0, (1 : ℚ); 0, 0]) ^ 2 = 0 := by
    rw [sq]; change (Matrix.mulVecLin !![0, (1 : ℚ); 0, 0]).comp
      (Matrix.mulVecLin !![0, (1 : ℚ); 0, 0]) = 0
    rw [← Matrix.mulVecLin_mul,
      show (!![0, (1 : ℚ); 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 1; 0, 0] = 0 from by
        ext a b; fin_cases a <;> fin_cases b <;> simp,
      Matrix.mulVecLin_zero]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact ⟨2, by rw [hm, ← pow_mul, (by omega : (m + 1) * 2 = 2 + 2 * m), pow_add, hsq, zero_mul]⟩

/-- The identity representation on `TauCeti.Quiver.OneLoop` in dimension $2$ over `ℚ` is not
nilpotent. -/
theorem not_isNilpotent_oneLoopIdWitness :
    ¬ TauCeti.RepSpace.IsNilpotent (fun _ _ _ ↦ LinearMap.id :
        TauCeti.dimensionRepSpace ℚ TauCeti.Quiver.OneLoop (fun _ ↦ 2)) := by
  intro hnil
  let idRep : TauCeti.dimensionRepSpace ℚ TauCeti.Quiver.OneLoop (fun _ ↦ 2) :=
    fun _ _ _ ↦ LinearMap.id
  obtain ⟨n, hn⟩ := hnil .vertex TauCeti.Quiver.OneLoop.loop.toPath (by simp)
  change idRep.evalPath TauCeti.Quiver.OneLoop.loop.toPath ^ n = 0 at hn
  rw [TauCeti.RepSpace.evalPath_toPath idRep TauCeti.Quiver.OneLoop.loop, show ∀ m : ℕ,
    (LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) ^ m = LinearMap.id by
      intro m; induction m with | zero => rfl | succ m ih =>
        rw [pow_succ]; change (LinearMap.id ^ m).comp LinearMap.id = LinearMap.id
        rw [ih, LinearMap.comp_id]] at hn
  have h0 := congrFun (LinearMap.congr_fun hn (fun _ ↦ 1)) 0; simp at h0

/-- Explicit evaluation of `Quiver.nullconeCountingPoly` on `TauCeti.Quiver.OneLoop` at dimension
$2$: $n_2(X) = X^2$. -/
theorem nullconeCountingPoly_oneLoop_two
    [∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b)] :
    nullconeCountingPoly TauCeti.Quiver.OneLoop (fun _ ↦ 2) = Polynomial.X ^ 2 := by
  let e1 : TauCeti.Quiver.OneLoop → ℕ := fun _ ↦ 1
  let e2 : TauCeti.Quiver.OneLoop → ℕ := fun _ ↦ 2
  have hne_iff : ∀ a : TauCeti.Quiver.OneLoop → ℕ, a ≠ 0 ↔ a .vertex ≠ 0 := fun a ↦
    ⟨fun h h0 ↦ h (funext fun v ↦ by cases v; exact h0), fun h0 h ↦ h0 (congrFun h .vertex)⟩
  rw [nullconeCountingPoly_eq_sum_orderedDimDecomps,
    show orderedDimDecomps TauCeti.Quiver.OneLoop (fun _ ↦ 2) = {[e2], [e1, e1]} by
      ext ds; rw [mem_orderedDimDecomps]; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hne, hsum⟩ ↦ ?_, ?_⟩
      · have hne_v : ∀ x ∈ ds, x .vertex ≠ 0 := fun x hx ↦ (hne_iff x).mp (hne x hx)
        rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
        · have := congrFun hsum .vertex; simp at this
        · exact Or.inl (congrArg (· :: [])
            (funext fun v ↦ by cases v; simpa [e2] using congrFun hsum .vertex))
        · have ha0 := hne_v a (by simp); have hb0 := hne_v b (by simp)
          have hab : a .vertex + b .vertex = 2 := by simpa using congrFun hsum .vertex
          rw [show a = e1 from funext fun v ↦ by cases v; dsimp [e1]; omega,
            show b = e1 from funext fun v ↦ by cases v; dsimp [e1]; omega]; exact Or.inr rfl
        · have := hne_v a (by simp); have := hne_v b (by simp); have := hne_v c (by simp)
          have hs := congrFun hsum .vertex; simp at hs; omega
      · rintro (rfl | rfl)
        · exact ⟨fun f hf ↦ (List.mem_singleton.mp hf) ▸ (hne_iff e2).mpr (by decide),
            funext fun v ↦ by cases v; rfl⟩
        · exact ⟨fun f hf ↦ (List.mem_cons.mp hf).elim (fun h ↦ h ▸ (hne_iff e1).mpr (by decide))
            (fun h ↦ (List.mem_singleton.mp h) ▸ (hne_iff e1).mpr (by decide)),
            funext fun v ↦ by cases v; rfl⟩, Finset.sum_pair (by decide)]
  dsimp [nullconeSummand]
  have hcard1 : Fintype.card (TauCeti.Quiver.OneLoop.vertex ⟶ TauCeti.Quiver.OneLoop.vertex) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨TauCeti.Quiver.OneLoop.loop, fun a ↦ Subsingleton.elim a _⟩
  rw [show nullconeExponent TauCeti.Quiver.OneLoop [e2] = 1 by simp [nullconeExponent, e2],
    show nullconeExponent TauCeti.Quiver.OneLoop [e1, e1] = 1 by
      simp [nullconeExponent, e1, hcard1],
    show (∑ _i : TauCeti.Quiver.OneLoop, (2 : ℕ)) = 2 by simp]
  simp [Fin.prod_univ_two, e1, e2, qBinom_succ_succ]; ring

/-- Over $\mathbb{F}_2$, the number of $2 \times 2$ nilpotent matrices on `TauCeti.Quiver.OneLoop`
equals $4$. -/
theorem card_nilpotentRepSpace_oneLoop_zmod2 :
    ((Nat.card { x : TauCeti.dimensionRepSpace (ZMod 2) TauCeti.Quiver.OneLoop (fun _ ↦ 2) //
        x.IsNilpotent } : ℕ) : ℤ) = 4 := by
  let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
    fun _ _ ↦ inferInstanceAs (Fintype PUnit)
  rw [card_nilpotentRepSpace_eq_eval_nullconeCountingPoly (ZMod 2) TauCeti.Quiver.OneLoop
    (fun _ ↦ 2), nullconeCountingPoly_oneLoop_two]; simp

/-- Every point on the acyclic two-arrow Kronecker quiver `TauCeti.Quiver.Kronecker Bool`,
including `kroneckerBoolPencilPoint`, is nilpotent. -/
theorem isNilpotent_kroneckerBoolPencilPoint :
    TauCeti.RepSpace.kroneckerBoolPencilPoint.IsNilpotent :=
  TauCeti.RepSpace.isNilpotent_of_isAcyclic TauCeti.Quiver.Kronecker.isAcyclic _

end Quiver

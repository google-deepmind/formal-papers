module

public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.Truncated.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Ghost

import PaperLib.AlgebraicGeometry.Prismatization.CartierWittDivisor

/-!
# Truncated Witt Towers, Operators, Ghost Morphisms, and Characteristic-Free Units

Operator calculus, exact tower sequences (`0 → W_k(R) →[V^n] W_{n + k}(R) → W_n(R) → 0`),
characteristic-free level-lowering Frobenius (`W_{n + 1}(R) →+* W_n(R)`), characteristic-`p`
Frobenius endomorphisms/automorphisms, truncated ghost morphisms and `[Invertible (p : R)]`
isomorphisms, and unconditional ghost unit characterizations (with Jacobson specialization and
sharpness witnesses over `ℚ`) for `WittVector p R` and `TruncatedWittVector p n R`, built on top of
`TauCeti.RingTheory.WittVector.Truncated.Basic` and
`TauCeti.RingTheory.WittVector.Truncated.Ghost`.

## Main declarations

* `WittVector.mapEquiv_symm_apply`, `WittVector.mapEquiv_refl`, `WittVector.mapEquiv_trans`.
* `TruncatedWittVector.instSubsingletonZero`, `TruncatedWittVector.instUniqueZero`,
  `TruncatedWittVector.instNontrivial`, `TruncatedWittVector.mapEquiv_def`,
  `TruncatedWittVector.coeff_mapEquiv`, `TruncatedWittVector.oneEquiv_toRingHom`.
* `TruncatedWittVector.teichmuller`, `TruncatedWittVector.ghostComponent_eq_sum`,
  `TruncatedWittVector.ghostMap`, `TruncatedWittVector.ghostEquiv`.
* `TruncatedWittVector.verschiebung`, `TruncatedWittVector.verschiebungIterate`,
  `TruncatedWittVector.mem_ker_truncate_iff_exists_verschiebungIterate`,
  `TruncatedWittVector.exact_verschiebungIterate_truncate`,
  `TruncatedWittVector.ker_truncate_sq_eq_bot_of_le`,
  `TruncatedWittVector.ker_truncate_one_two_int_sq_ne_bot`.
* `TruncatedWittVector.frobenius`, `TruncatedWittVector.frobenius_verschiebung`,
  `TruncatedWittVector.verschiebung_mul_frobenius`, `TruncatedWittVector.frobeniusEnd`,
  `TruncatedWittVector.map_frobeniusEnd`, `TruncatedWittVector.frobeniusEquiv`.
* `WittVector.add_iterate_verschiebung_coeff_of_lt`,
  `WittVector.add_iterate_verschiebung_coeff_self`,
  `WittVector.mul_iterate_verschiebung_coeff_self`,
  `WittVector.isUnit_iff_forall_isUnit_ghostComponent`,
  `TruncatedWittVector.isUnit_iff_forall_isUnit_ghostComponent`,
  `TruncatedWittVector.isUnit_iff_isUnit_coeff_zero_of_mem_jacobson`,
  `TruncatedWittVector.isUnit_iff_isUnit_coeff_zero`,
  `TruncatedWittVector.exists_isUnit_coeff_zero_and_not_isUnit_rat`,
  `WittVector.exists_isUnit_coeff_zero_and_not_isUnit_rat`.

## References

* Wenping Ma, *New Quadriphase Sequences families with Larger Linear Span and Size*,
  arXiv:1101.3398 (2011) (source licensed under CC BY 3.0).
-/

public section

namespace WittVector

section Functoriality
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
local notation "𝕎" => WittVector p

@[simp, grind =] theorem mapEquiv_symm_apply (e : R ≃+* S) (y : 𝕎 S) :
    (mapEquiv (p := p) e).symm y = map e.symm.toRingHom y := by
  rw [mapEquiv_symm, mapEquiv_apply]; rfl

@[simp, grind =] theorem mapEquiv_refl :
    mapEquiv (p := p) (RingEquiv.refl R) = RingEquiv.refl (𝕎 R) := by
  ext x n; simp only [coeff_mapEquiv, RingEquiv.refl_apply]

/-- Transitivity of `WittVector.mapEquiv` along composed ring equivalences. -/
theorem mapEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (mapEquiv (p := p) e₁).trans (mapEquiv e₂) = mapEquiv (e₁.trans e₂) := by
  ext x n; simp only [RingEquiv.trans_apply, coeff_mapEquiv]
end Functoriality

end WittVector

namespace TruncatedWittVector

/-! ### 1. Functoriality and Boundary Lengths (`W₀(R)` and `W₁(R)`) -/

section BoundaryInstances

/-- At length `0`, `TruncatedWittVector p 0 R` is a `Subsingleton`. -/
instance instSubsingletonZero (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    Subsingleton (TruncatedWittVector p 0 R) :=
  ⟨fun _ _ ↦ ext fun i ↦ Fin.elim0 i⟩

/-- At length `0`, `TruncatedWittVector p 0 R` has a unique element for any `[Inhabited R]`,
definitionally compatible with Mathlib's `Inhabited (TruncatedWittVector p 0 R)` instance. -/
instance instUniqueZero (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Inhabited R] :
    Unique (TruncatedWittVector p 0 R) :=
  { (inferInstance : Inhabited (TruncatedWittVector p 0 R)) with
    uniq := fun _ ↦ Subsingleton.elim _ _ }

/-- For `n ≠ 0` and `[Nontrivial R]`, `TruncatedWittVector p n R` is `Nontrivial`. -/
instance instNontrivial (p n : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [NeZero n]
    [Nontrivial R] :
    Nontrivial (TruncatedWittVector p n R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  refine ⟨⟨mk p fun _ ↦ a, mk p fun _ ↦ b, fun h ↦ hab ?_⟩⟩
  simpa only [coeff_mk] using congrArg (coeff (0 : Fin n)) h

end BoundaryInstances

section FunctorialityAndBoundary
variable {p n m : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Underlying ring homomorphism of `TruncatedWittVector.mapEquiv n e` is `map n e.toRingHom`. -/
theorem mapEquiv_def (e : R ≃+* S) :
    (mapEquiv (p := p) n e).toRingHom = map n e.toRingHom := by
  ext x i
  rw [RingEquiv.coe_toRingHom, mapEquiv_apply, map_coeff, map_coeff]; rfl

@[simp, grind =] theorem mapEquiv_symm_apply (e : R ≃+* S) (y : TruncatedWittVector p n S) :
    (mapEquiv n e).symm y = map n e.symm.toRingHom y := by
  rw [mapEquiv_symm, mapEquiv_apply]; rfl

/-- The `i`-th Witt coordinate of `TruncatedWittVector.mapEquiv n e x` is `e (x.coeff i)`. -/
theorem coeff_mapEquiv (e : R ≃+* S) (x : TruncatedWittVector p n R) (i : Fin n) :
    (mapEquiv n e x).coeff i = e (x.coeff i) := by
  rw [mapEquiv_apply, map_coeff]; rfl

@[simp, grind =] theorem mapEquiv_refl :
    mapEquiv (p := p) n (RingEquiv.refl R) = RingEquiv.refl (TruncatedWittVector p n R) := by
  ext x i
  simp only [mapEquiv_apply, map_coeff, RingEquiv.refl_apply]; rfl

/-- Transitivity of `TruncatedWittVector.mapEquiv` along composed ring equivalences. -/
theorem mapEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (mapEquiv (p := p) n e₁).trans (mapEquiv n e₂) = mapEquiv n (e₁.trans e₂) := by
  ext x i
  simp only [RingEquiv.trans_apply, mapEquiv_apply, map_coeff]; rfl

/-- Underlying ring homomorphism of `oneEquiv` is `constantCoeff`. -/
theorem oneEquiv_toRingHom :
    (oneEquiv p R).toRingHom = constantCoeff := by
  ext x
  rw [RingEquiv.coe_toRingHom, oneEquiv_apply, constantCoeff_apply]

@[simp, grind =] theorem coeff_oneEquiv_symm (r : R) (i : Fin 1) :
    ((oneEquiv p R).symm r).coeff i = r := by
  rw [Fin.eq_zero i, oneEquiv_symm_apply_coeff]

/-- Compatibility of `oneEquiv` with `WittVector.truncate 1`. -/
@[grind =] theorem oneEquiv_wittVector_truncate (x : WittVector p R) :
    oneEquiv p R (WittVector.truncate 1 x) = x.coeff 0 := by
  rw [oneEquiv_apply, WittVector.coeff_truncate, Fin.val_zero]
end FunctorialityAndBoundary

/-! ### 2. Truncated Teichmüller and Ghost Morphisms -/

section TeichmullerAndGhost
variable {p n m : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- Truncated Teichmüller multiplicative monoid homomorphism `[·]_n : R →* W_n(R)` defined as
`WittVector.truncate n ∘ WittVector.teichmuller p`. -/
@[expose] noncomputable def teichmuller : R →* TruncatedWittVector p n R :=
  (WittVector.truncate n).toMonoidHom.comp (WittVector.teichmuller p)

/-- Explicit definition of `TruncatedWittVector.teichmuller` via `WittVector.teichmuller`. -/
theorem teichmuller_def :
    teichmuller (p := p) (n := n) (R := R) =
      (WittVector.truncate n).toMonoidHom.comp (WittVector.teichmuller p) := rfl

@[simp, grind =] theorem teichmuller_zero : teichmuller (p := p) (n := n) (0 : R) = 0 := by
  change WittVector.truncate n (WittVector.teichmuller p (0 : R)) = 0
  rw [WittVector.teichmuller_zero, map_zero]

@[simp, grind =] theorem coeff_teichmuller_zero [NeZero n] (r : R) :
    (teichmuller (p := p) (n := n) r).coeff 0 = r := by
  change (WittVector.truncate n (WittVector.teichmuller p r)).coeff 0 = r
  rw [WittVector.coeff_truncate, Fin.val_zero, WittVector.teichmuller_coeff_zero]

/-- For any index `i : Fin n` with `(i : ℕ) ≠ 0`, `(teichmuller r).coeff i = 0`. -/
@[simp, grind =] theorem coeff_teichmuller_of_ne_zero (r : R) {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    (teichmuller (p := p) (n := n) r).coeff i = 0 := by
  change (WittVector.truncate n (WittVector.teichmuller p r)).coeff i = 0
  rw [WittVector.coeff_truncate]
  exact WittVector.teichmuller_coeff_pos p r i (Nat.pos_of_ne_zero hi)

@[simp, grind =] theorem truncate_teichmuller (hm : n ≤ m) (r : R) :
    truncate hm (teichmuller (p := p) (n := m) r) = teichmuller r :=
  truncate_wittVector_truncate hm (WittVector.teichmuller p r)

@[simp, grind =] theorem map_teichmuller (f : R →+* S) (r : R) :
    map n f (teichmuller (p := p) (n := n) r) = teichmuller (f r) := by
  change map n f (WittVector.truncate n (WittVector.teichmuller p r)) =
    WittVector.truncate n (WittVector.teichmuller p (f r))
  rw [map_wittVector_truncate, WittVector.map_teichmuller]

/-- Explicit Witt polynomial formula `w_i^{(n)}(x) = ∑_{j = 0}^i p^j x_j^{p^{i - j}}`. -/
theorem ghostComponent_eq_sum (i : Fin n) (x : TruncatedWittVector p n R) :
    ghostComponent i x =
      ∑ j : Fin ((i : ℕ) + 1),
        (p : R) ^ (j : ℕ) *
          x.coeff ⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp j.is_lt) i.is_lt⟩ ^ p ^ ((i : ℕ) - j) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [ghostComponent_wittVector_truncate, WittVector.ghostComponent_apply, aeval_wittPolynomial,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [WittVector.coeff_truncate]

/-- Truncated ghost ring homomorphism `w^{(n)} : W_n(R) →+* (Fin n → R)` assembling all
`TruncatedWittVector.ghostComponent i` for `i : Fin n`. -/
@[expose] noncomputable def ghostMap : TruncatedWittVector p n R →+* (Fin n → R) :=
  RingHom.pi ghostComponent

/-- Explicit definition of `TruncatedWittVector.ghostMap` as `RingHom.pi ghostComponent`. -/
theorem ghostMap_def : ghostMap (p := p) (n := n) (R := R) = RingHom.pi ghostComponent := rfl

@[simp, grind =] theorem ghostMap_apply (x : TruncatedWittVector p n R) (i : Fin n) :
    ghostMap x i = ghostComponent i x := rfl

/-- At index `0` (`n ≥ 1`), the zeroth truncated ghost component equals `constantCoeff`. -/
theorem ghostComponent_zero_eq_constantCoeff [NeZero n] :
    ghostComponent (p := p) (R := R) (0 : Fin n) = constantCoeff := by
  ext x; obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [ghostComponent_wittVector_truncate, Fin.val_zero, WittVector.ghostComponent_apply,
    wittPolynomial_zero, MvPolynomial.aeval_X, constantCoeff_apply, WittVector.coeff_truncate,
    Fin.val_zero]

/-- When `(p : R)` is invertible in `R`, the truncated ghost map `w^{(n)} : W_n(R) ≃+* (Fin n → R)`
is a ring isomorphism. -/
@[expose] noncomputable def ghostEquiv [Invertible (p : R)] :
    TruncatedWittVector p n R ≃+* (Fin n → R) :=
  { ghostMap (p := p) (n := n) (R := R) with
    toFun := ghostMap
    invFun g := WittVector.truncate n ((WittVector.ghostEquiv p R).symm
      fun m ↦ if hm : m < n then g ⟨m, hm⟩ else 0)
    left_inv x :=
      ghostComponents_injective (isUnit_of_invertible (p : R)).mem_nonZeroDivisors <|
        funext fun ⟨i, hi⟩ ↦ by
          dsimp only
          rw [ghostComponent_wittVector_truncate]
          exact (congrFun ((WittVector.ghostEquiv p R).apply_symm_apply
            fun m ↦ if hm : m < n then ghostMap x ⟨m, hm⟩ else 0) i).trans (dite_eq_left hi)
    right_inv g := funext fun ⟨i, hi⟩ ↦ by
      rw [ghostMap_apply, ghostComponent_wittVector_truncate]
      exact (congrFun ((WittVector.ghostEquiv p R).apply_symm_apply
        fun m ↦ if hm : m < n then g ⟨m, hm⟩ else 0) i).trans (dite_eq_left hi) }

/-- Underlying ring homomorphism of `TruncatedWittVector.ghostEquiv` is `ghostMap`. -/
theorem ghostEquiv_def [Invertible (p : R)] :
    (ghostEquiv (p := p) (n := n) (R := R)).toRingHom = ghostMap := rfl

@[simp, grind =] theorem ghostEquiv_apply [Invertible (p : R)] (x : TruncatedWittVector p n R) :
    ghostEquiv x = ghostMap x := rfl

@[simp, grind =] theorem ghostComponent_ghostEquiv_symm [Invertible (p : R)] (g : Fin n → R)
    (i : Fin n) : ghostComponent i ((ghostEquiv (p := p) (n := n) (R := R)).symm g) = g i :=
  congrFun ((ghostEquiv (p := p) (n := n) (R := R)).apply_symm_apply g) i
end TeichmullerAndGhost

/-! ### 3. Truncated Verschiebung, Frobenius, and Exact Tower Sequences -/

section VerschiebungAndExactness
variable {p n k m : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

private theorem ker_wittVector_truncate_le_ker_verschiebung (n : ℕ) :
    AddMonoidHom.ker (WittVector.truncate (p := p) (R := R) n).toAddMonoidHom ≤
      AddMonoidHom.ker ((WittVector.truncate (n + 1)).toAddMonoidHom.comp
        WittVector.verschiebung) := fun x hx ↦ by
  have hx' : x ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) n) := hx
  rw [WittVector.mem_ker_truncate] at hx'
  change WittVector.truncate (n + 1) (WittVector.verschiebung x) = 0
  rw [← RingHom.mem_ker, WittVector.mem_ker_truncate]; rintro (_ | i) hi
  · exact WittVector.verschiebung_coeff_zero x
  · rw [WittVector.verschiebung_coeff_succ]; exact hx' i (Nat.lt_of_succ_lt_succ hi)

/-- Truncated Verschiebung `V : W_n(R) →+ W_{n + 1}(R)`, descending `WittVector.verschiebung`
along `WittVector.truncate`. -/
noncomputable def verschiebung :
    TruncatedWittVector p n R →+ TruncatedWittVector p (n + 1) R :=
  AddMonoidHom.liftOfRightInverse (WittVector.truncate n).toAddMonoidHom out
    (fun x ↦ truncateFun_out x)
    ⟨(WittVector.truncate (n + 1)).toAddMonoidHom.comp WittVector.verschiebung,
      ker_wittVector_truncate_le_ker_verschiebung n⟩

/-- Explicit evaluation of `TruncatedWittVector.verschiebung` via `TruncatedWittVector.out`. -/
theorem verschiebung_def (x : TruncatedWittVector p n R) :
    verschiebung x = WittVector.truncate (n + 1) (WittVector.verschiebung x.out) := by
  conv_lhs => rw [← truncateFun_out x]
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x.out

@[simp, grind =] theorem verschiebung_wittVector_truncate (x : WittVector p R) :
    verschiebung (WittVector.truncate n x) =
      WittVector.truncate (n + 1) (WittVector.verschiebung x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

@[simp, grind =] theorem coeff_verschiebung_zero (x : TruncatedWittVector p n R) :
    (verschiebung x).coeff 0 = 0 := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [verschiebung_wittVector_truncate, WittVector.coeff_truncate, Fin.val_zero,
    WittVector.verschiebung_coeff_zero]

@[simp, grind =] theorem coeff_verschiebung_succ (x : TruncatedWittVector p n R) (i : Fin n) :
    (verschiebung x).coeff i.succ = x.coeff i := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [verschiebung_wittVector_truncate, WittVector.coeff_truncate, Fin.val_succ,
    WittVector.verschiebung_coeff_succ, WittVector.coeff_truncate]

/-- Truncated Verschiebung `V : W_n(R) →+ W_{n + 1}(R)` is injective. -/
theorem verschiebung_injective :
    Function.Injective (verschiebung (p := p) (n := n) (R := R)) := fun _ _ hxy ↦
  ext fun i ↦ by simpa only [coeff_verschiebung_succ] using congrArg (coeff i.succ) hxy

@[simp, grind =] theorem map_verschiebung (f : R →+* S) (x : TruncatedWittVector p n R) :
    map (n + 1) f (verschiebung x) = verschiebung (map n f x) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [verschiebung_wittVector_truncate, map_wittVector_truncate, map_wittVector_truncate,
    verschiebung_wittVector_truncate, WittVector.map_verschiebung]

/-- Truncated Verschiebung commutes with truncation `truncate : W_{m + 1}(R) →+* W_{n + 1}(R)`. -/
@[simp, grind =] theorem truncate_verschiebung (hm : n ≤ m) (x : TruncatedWittVector p m R) :
    truncate (Nat.succ_le_succ hm) (verschiebung x) = verschiebung (truncate hm x) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p m R x
  rw [verschiebung_wittVector_truncate, truncate_wittVector_truncate,
    truncate_wittVector_truncate, verschiebung_wittVector_truncate]

private noncomputable def wittVerschiebungIterateHom (n : ℕ) :
    WittVector p R →+ WittVector p R where
  toFun := WittVector.verschiebung^[n]
  map_zero' := iterate_map_zero WittVector.verschiebung n
  map_add' := iterate_map_add WittVector.verschiebung n

private theorem ker_wittVector_truncate_le_ker_verschiebungIterate (n k : ℕ) :
    AddMonoidHom.ker (WittVector.truncate (p := p) (R := R) k).toAddMonoidHom ≤
      AddMonoidHom.ker ((WittVector.truncate (n + k)).toAddMonoidHom.comp
        (wittVerschiebungIterateHom n)) := fun x hx ↦ by
  have hx' : x ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) k) := hx
  rw [WittVector.mem_ker_truncate] at hx'
  change WittVector.truncate (n + k) (WittVector.verschiebung^[n] x) = 0
  rw [← RingHom.mem_ker, WittVector.mem_ker_truncate]; intro j hj
  by_cases hjn : j < n
  · exact WittVector.iterate_verschiebung_coeff_eq_zero x hjn
  · rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hjn), WittVector.iterate_verschiebung_coeff]
    exact hx' (j - n) (by omega)

/-- The `n`-fold shifted Verschiebung additive homomorphism `V^n : W_k(R) →+ W_{n + k}(R)`,
descending `WittVector.verschiebung^[n]` along `WittVector.truncate`. -/
noncomputable def verschiebungIterate (n : ℕ) {k : ℕ} :
    TruncatedWittVector p k R →+ TruncatedWittVector p (n + k) R :=
  AddMonoidHom.liftOfRightInverse (WittVector.truncate k).toAddMonoidHom out
    (fun x ↦ truncateFun_out x)
    ⟨(WittVector.truncate (n + k)).toAddMonoidHom.comp (wittVerschiebungIterateHom n),
      ker_wittVector_truncate_le_ker_verschiebungIterate n k⟩

/-- Explicit evaluation of `TruncatedWittVector.verschiebungIterate` via
`TruncatedWittVector.out`. -/
theorem verschiebungIterate_def (n : ℕ) {k : ℕ} (y : TruncatedWittVector p k R) :
    verschiebungIterate n y = WittVector.truncate (n + k) (WittVector.verschiebung^[n] y.out) := by
  conv_lhs => rw [← truncateFun_out y]
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y.out

@[simp, grind =] theorem verschiebungIterate_wittVector_truncate (n : ℕ) {k : ℕ}
    (x : WittVector p R) :
    verschiebungIterate n (WittVector.truncate k x) =
      WittVector.truncate (n + k) (WittVector.verschiebung^[n] x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

@[simp, grind =] theorem coeff_verschiebungIterate_of_lt (n : ℕ) {k : ℕ}
    (y : TruncatedWittVector p k R) {j : Fin (n + k)} (hj : (j : ℕ) < n) :
    (verschiebungIterate n y).coeff j = 0 := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p k R y
  rw [verschiebungIterate_wittVector_truncate, WittVector.coeff_truncate]
  exact WittVector.iterate_verschiebung_coeff_eq_zero w hj

@[simp, grind =] theorem coeff_verschiebungIterate_add (n : ℕ) {k : ℕ}
    (y : TruncatedWittVector p k R) (i : Fin k) :
    (verschiebungIterate n y).coeff ⟨n + i, Nat.add_lt_add_left i.is_lt n⟩ = y.coeff i := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p k R y
  rw [verschiebungIterate_wittVector_truncate, WittVector.coeff_truncate, Fin.val_mk,
    Nat.add_comm n i, WittVector.iterate_verschiebung_coeff, WittVector.coeff_truncate]

/-- The `n`-fold shifted Verschiebung `V^n : W_k(R) →+ W_{n + k}(R)` is injective. -/
theorem verschiebungIterate_injective (n : ℕ) {k : ℕ} :
    Function.Injective (verschiebungIterate (p := p) (R := R) n (k := k)) := fun _ _ hxy ↦
  ext fun i ↦ by
    simpa only [coeff_verschiebungIterate_add] using
      congrArg (coeff ⟨n + i, Nat.add_lt_add_left i.is_lt n⟩) hxy

@[simp, grind =] theorem map_verschiebungIterate (f : R →+* S) (n : ℕ) {k : ℕ}
    (y : TruncatedWittVector p k R) :
    map (n + k) f (verschiebungIterate n y) = verschiebungIterate n (map k f y) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p k R y
  rw [verschiebungIterate_wittVector_truncate, map_wittVector_truncate, map_wittVector_truncate,
    verschiebungIterate_wittVector_truncate,
    Function.Semiconj.iterate_right (WittVector.map_verschiebung f) n w]

/-- Iterated truncated Verschiebung `verschiebungIterate n` commutes with `truncate hm`. -/
@[simp, grind =] theorem truncate_verschiebungIterate (n : ℕ) {k m : ℕ} (hm : k ≤ m)
    (y : TruncatedWittVector p m R) :
    truncate (Nat.add_le_add_left hm n) (verschiebungIterate n y) =
      verschiebungIterate n (truncate hm y) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p m R y
  rw [verschiebungIterate_wittVector_truncate, truncate_wittVector_truncate,
    truncate_wittVector_truncate, verschiebungIterate_wittVector_truncate]

/-- An element `x : W_{n + k}(R)` lies in `ker(truncate : W_{n + k}(R) →+* W_n(R))` if and only if
`x` lies in the image of `verschiebungIterate n : W_k(R) →+ W_{n + k}(R)`. -/
theorem mem_ker_truncate_iff_exists_verschiebungIterate {x : TruncatedWittVector p (n + k) R} :
    x ∈ RingHom.ker (truncate (p := p) (R := R) (Nat.le_add_right n k)) ↔
      ∃ y : TruncatedWittVector p k R, verschiebungIterate n y = x := by
  refine ⟨fun hx ↦ ⟨mk p fun i ↦ x.coeff ⟨n + i, Nat.add_lt_add_left i.is_lt n⟩,
    ext fun ⟨j, hj⟩ ↦ ?_⟩, ?_⟩
  · by_cases hjn : j < n
    · rw [coeff_verschiebungIterate_of_lt n _ hjn]
      have h0 : (truncate (Nat.le_add_right n k) x).coeff ⟨j, hjn⟩ = 0 := by
        rw [RingHom.mem_ker.mp hx, coeff_zero]
      rw [coeff_truncate] at h0; exact h0.symm
    · have hlt : j - n < k := by omega
      have hidx : (⟨n + (j - n), Nat.add_lt_add_left hlt n⟩ : Fin (n + k)) = ⟨j, hj⟩ := by
        ext; exact Nat.add_sub_of_le (Nat.le_of_not_lt hjn)
      rw [← hidx, coeff_verschiebungIterate_add n _ ⟨j - n, hlt⟩, coeff_mk]
  · rintro ⟨y, rfl⟩; rw [RingHom.mem_ker]; ext ⟨j, hj⟩
    rw [coeff_truncate, coeff_zero]; exact coeff_verschiebungIterate_of_lt n y hj

/-- **Exactness of the truncated Witt tower sequence**:
`0 → W_k(R) →[V^n] W_{n + k}(R) →[truncate] W_n(R) → 0` is exact at `W_{n + k}(R)`. -/
theorem exact_verschiebungIterate_truncate :
    Function.Exact (verschiebungIterate (p := p) (R := R) n (k := k))
      (truncate (p := p) (R := R) (Nat.le_add_right n k)) :=
  fun _ ↦ mem_ker_truncate_iff_exists_verschiebungIterate

/-- **Square-zero truncation kernel in characteristic `p`**: over a ring `R` of characteristic `p`,
for all `n, k : ℕ` with `k ≤ n`, `ker(W_{n + k}(R) →+* W_n(R))` satisfies `I_{n, k}^2 = ⊥`. -/
theorem ker_truncate_sq_eq_bot_of_le [CharP R p] (hk : k ≤ n) :
    RingHom.ker (truncate (p := p) (R := R) (Nat.le_add_right n k)) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]; intro x hx y hy; rw [Ideal.mem_bot]
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective p (n + k) R x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective p (n + k) R y
  rw [RingHom.mem_ker, truncate_wittVector_truncate, ← RingHom.mem_ker,
    WittVector.mem_ker_truncate] at hx hy
  rw [← map_mul, WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  exact fun _ _ ↦ WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)

/-- **Mixed-characteristic non-square-zero witness**: over `ℤ`, the truncation kernel
`ker(W₂(ℤ) →+* W₁(ℤ))` has nonzero square, witnessed by `V(1)^2` having first coordinate `p ≠ 0`. -/
theorem ker_truncate_one_two_int_sq_ne_bot :
    RingHom.ker (truncate (p := p) (R := ℤ) (Nat.le_succ 1)) ^ 2 ≠ ⊥ := by
  intro hbot
  let v₁ : TruncatedWittVector p 2 ℤ := WittVector.truncate 2 (WittVector.verschiebung 1)
  have hv₁ : v₁ ∈ RingHom.ker (truncate (p := p) (R := ℤ) (Nat.le_succ 1)) := by
    rw [RingHom.mem_ker, truncate_wittVector_truncate, ← RingHom.mem_ker,
      WittVector.mem_ker_truncate]
    intro i hi; rw [Nat.lt_one_iff.mp hi, WittVector.verschiebung_coeff_zero]
  have hsq : v₁ * v₁ ∈ RingHom.ker (truncate (p := p) (R := ℤ) (Nat.le_succ 1)) ^ 2 := by
    rw [pow_two]; exact Ideal.mul_mem_mul hv₁ hv₁
  rw [hbot, Ideal.mem_bot] at hsq
  have hc1 := congrArg (coeff 1) hsq
  have hmul : WittVector.verschiebung (1 : WittVector p ℤ) * WittVector.verschiebung 1 =
      WittVector.verschiebung (p : WittVector p ℤ) := by
    rw [← WittVector.verschiebung_mul_frobenius, one_mul, WittVector.frobenius_verschiebung,
      one_mul]
  dsimp only [v₁] at hc1
  rw [← map_mul, hmul, WittVector.coeff_truncate, Fin.val_one, WittVector.verschiebung_coeff_succ,
    WittVector.natCast_p_coeff_zero ℤ, coeff_zero] at hc1
  exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) hc1
end VerschiebungAndExactness

section Frobenius
variable {p n m : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

private theorem ker_wittVector_truncate_succ_le_ker_frobenius (n : ℕ) :
    RingHom.ker (WittVector.truncate (p := p) (R := R) (n + 1)) ≤
      RingHom.ker ((WittVector.truncate n).comp WittVector.frobenius) := fun z hz ↦ by
  rw [WittVector.mem_ker_truncate] at hz
  set u := z.shift 1
  have hu : z = WittVector.teichmuller p (z.coeff 0) + WittVector.verschiebung u :=
    WittVector.eq_teichmuller_add_verschiebung_shift z
  rw [hz 0 (Nat.succ_pos n), WittVector.teichmuller_zero, zero_add] at hu
  have hu_ker : u ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) n) := by
    rw [WittVector.mem_ker_truncate]; intro j hj
    have hzj := hz (j + 1) (Nat.succ_lt_succ hj)
    rwa [hu, WittVector.verschiebung_coeff_succ] at hzj
  rw [RingHom.mem_ker, RingHom.comp_apply, hu, WittVector.frobenius_verschiebung, map_mul,
    RingHom.mem_ker.mp hu_ker, zero_mul]

/-- Characteristic-free level-lowering truncated Frobenius ring homomorphism
`F : W_{n + 1}(R) →+* W_n(R)`, descending `WittVector.frobenius` along `WittVector.truncate`. -/
noncomputable def frobenius :
    TruncatedWittVector p (n + 1) R →+* TruncatedWittVector p n R :=
  RingHom.liftOfRightInverse (WittVector.truncate (n + 1)) out truncateFun_out
    ⟨(WittVector.truncate n).comp WittVector.frobenius,
      ker_wittVector_truncate_succ_le_ker_frobenius n⟩

/-- Explicit evaluation of `TruncatedWittVector.frobenius` via `TruncatedWittVector.out`. -/
theorem frobenius_def (x : TruncatedWittVector p (n + 1) R) :
    frobenius x = WittVector.truncate n (WittVector.frobenius x.out) := by
  conv_lhs => rw [← truncateFun_out x]
  exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ x.out

@[simp, grind =] theorem frobenius_wittVector_truncate (x : WittVector p R) :
    frobenius (WittVector.truncate (n + 1) x) = WittVector.truncate n (WittVector.frobenius x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- Level-lowering truncated Frobenius commutes with truncation `truncate`. -/
@[simp, grind =] theorem frobenius_truncate (hm : n ≤ m) (x : TruncatedWittVector p (m + 1) R) :
    frobenius (truncate (Nat.succ_le_succ hm) x) = truncate hm (frobenius x) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p (m + 1) R x
  rw [truncate_wittVector_truncate, frobenius_wittVector_truncate,
    frobenius_wittVector_truncate, truncate_wittVector_truncate]

@[simp, grind =] theorem map_frobenius (f : R →+* S) (x : TruncatedWittVector p (n + 1) R) :
    map n f (frobenius x) = frobenius (map (n + 1) f x) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  rw [frobenius_wittVector_truncate, map_wittVector_truncate, map_wittVector_truncate,
    frobenius_wittVector_truncate, WittVector.map_frobenius f w]

/-- Over any commutative ring `R`, `F(V(x)) = x * p` in `W_n(R)`. -/
@[simp, grind =] theorem frobenius_verschiebung (x : TruncatedWittVector p n R) :
    frobenius (verschiebung x) = x * (p : TruncatedWittVector p n R) := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [verschiebung_wittVector_truncate, frobenius_wittVector_truncate,
    WittVector.frobenius_verschiebung, map_mul, map_natCast]

/-- Projection formula for truncated Frobenius and Verschiebung:
`V(x * F(y)) = V(x) * y` in `W_{n + 1}(R)`. -/
theorem verschiebung_mul_frobenius (x : TruncatedWittVector p n R)
    (y : TruncatedWittVector p (n + 1) R) :
    verschiebung (x * frobenius y) = verschiebung x * y := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective p n R x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective p (n + 1) R y
  rw [frobenius_wittVector_truncate, ← map_mul, verschiebung_wittVector_truncate,
    WittVector.verschiebung_mul_frobenius, verschiebung_wittVector_truncate, ← map_mul]

section CharP
variable [CharP R p]

/-- Characteristic-`p` truncated Frobenius ring endomorphism `F_n : W_n(R) →+* W_n(R)` acting
coordinatewise as `x_i ↦ x_i ^ p`. -/
@[expose] noncomputable def frobeniusEnd :
    TruncatedWittVector p n R →+* TruncatedWittVector p n R :=
  map n (_root_.frobenius R p)

/-- Explicit definition of `frobeniusEnd` as
`TruncatedWittVector.map n (_root_.frobenius R p)`. -/
theorem frobeniusEnd_def :
    frobeniusEnd (p := p) (n := n) (R := R) = map n (_root_.frobenius R p) := rfl

@[simp, grind =] theorem coeff_frobeniusEnd (x : TruncatedWittVector p n R) (i : Fin n) :
    (frobeniusEnd x).coeff i = x.coeff i ^ p := by
  rw [frobeniusEnd_def, map_coeff, _root_.frobenius_def]

@[simp, grind =] theorem frobeniusEnd_wittVector_truncate (x : WittVector p R) :
    frobeniusEnd (WittVector.truncate n x) = WittVector.truncate n (WittVector.frobenius x) :=
  map_frobenius_wittVector_truncate n x

/-- Truncation `truncate hm` commutes with the characteristic-`p` Frobenius endomorphism
`frobeniusEnd`. -/
@[simp, grind =] theorem truncate_frobeniusEnd (hm : n ≤ m) (x : TruncatedWittVector p m R) :
    truncate hm (frobeniusEnd x) = frobeniusEnd (truncate hm x) := by
  rw [frobeniusEnd_def, frobeniusEnd_def, map_truncate]

/-- Functorial pushforward `TruncatedWittVector.map n f` commutes with `frobeniusEnd` between rings
of characteristic `p`. -/
@[simp, grind =] theorem map_frobeniusEnd [CharP S p] (f : R →+* S)
    (x : TruncatedWittVector p n R) :
    map n f (frobeniusEnd x) = frobeniusEnd (map n f x) := by
  ext i
  simp only [map_coeff, coeff_frobeniusEnd, map_pow]

/-- In characteristic `p`, composing `frobeniusEnd` with `truncate : W_{n + 1}(R) →+* W_n(R)`
recovers the level-lowering `TruncatedWittVector.frobenius`. -/
theorem frobeniusEnd_truncate_succ_eq_frobenius (x : TruncatedWittVector p (n + 1) R) :
    frobeniusEnd (truncate (Nat.le_succ n) x) = frobenius x := by
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  rw [truncate_wittVector_truncate, frobeniusEnd_wittVector_truncate,
    frobenius_wittVector_truncate]

/-- Truncated Verschiebung commutes with the characteristic-`p` Frobenius endomorphism
`frobeniusEnd`. -/
@[simp, grind =] theorem verschiebung_frobeniusEnd (x : TruncatedWittVector p n R) :
    verschiebung (frobeniusEnd x) = frobeniusEnd (verschiebung x) := by
  rw [frobeniusEnd_def, frobeniusEnd_def, map_verschiebung]

@[simp, grind =] theorem verschiebungIterate_frobeniusEnd (k : ℕ) (x : TruncatedWittVector p n R) :
    verschiebungIterate k (frobeniusEnd x) = frobeniusEnd (verschiebungIterate k x) := by
  rw [frobeniusEnd_def, frobeniusEnd_def, map_verschiebungIterate]

/-- Over a perfect ring `R` of characteristic `p`, `TruncatedWittVector.frobeniusEnd` upgrades to a
ring automorphism `W_n(R) ≃+* W_n(R)`. -/
@[expose] noncomputable def frobeniusEquiv [PerfectRing R p] :
    TruncatedWittVector p n R ≃+* TruncatedWittVector p n R :=
  mapEquiv n (_root_.frobeniusEquiv R p)

/-- Explicit definition of `frobeniusEquiv` as `mapEquiv n (_root_.frobeniusEquiv R p)`. -/
theorem frobeniusEquiv_def [PerfectRing R p] :
    frobeniusEquiv (p := p) (n := n) (R := R) = mapEquiv n (_root_.frobeniusEquiv R p) := rfl

@[simp, grind =] theorem frobeniusEquiv_apply [PerfectRing R p] (x : TruncatedWittVector p n R) :
    frobeniusEquiv x = frobeniusEnd x := by
  ext i
  rw [frobeniusEquiv_def, mapEquiv_apply, map_coeff, coeff_frobeniusEnd]; rfl

@[simp, grind =] theorem coeff_frobeniusEquiv_symm [PerfectRing R p]
    (x : TruncatedWittVector p n R) (i : Fin n) :
    ((frobeniusEquiv (p := p) (n := n) (R := R)).symm x).coeff i =
      (_root_.frobeniusEquiv R p).symm (x.coeff i) := by
  rw [frobeniusEquiv_def, mapEquiv_symm_apply, map_coeff]; rfl
end CharP
end Frobenius

end TruncatedWittVector

/-! ### 4. Characteristic-Free Ghost Unit Criterion and Jacobson Specialization -/

namespace WittVector

section GhostUnits
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
local notation "𝕎" => WittVector p

/-- Adding an `n`-fold Verschiebung term `V^n(z)` leaves all Witt coordinates strictly below `n`
unchanged: `(x + V^n(z))_i = x_i` for `i < n`. -/
@[simp, grind =] theorem add_iterate_verschiebung_coeff_of_lt (x z : 𝕎 R) {n i : ℕ} (hi : i < n) :
    (x + verschiebung^[n] z).coeff i = x.coeff i := by
  have htrunc : truncate n (x + verschiebung^[n] z) = truncate n x := by
    rw [map_add, show truncate n (verschiebung^[n] z) = 0 from
      (mem_ker_truncate n _).mpr fun j hj ↦
        iterate_verschiebung_coeff_eq_zero z hj, add_zero]
  simpa only [coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) htrunc

private theorem ghostComponent_iterate_verschiebung (z : 𝕎 R) (n : ℕ) :
    ghostComponent n (verschiebung^[n] z) = (p : R) ^ n * z.coeff 0 := by
  induction n with
  | zero => simp [ghostComponent_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ghostComponent_verschiebung, ih, pow_succ']; ring

/-- Adding an `n`-fold Verschiebung term `V^n(z)` shifts the `n`-th Witt coordinate additively by
`z_0`: `(x + V^n(z))_n = x_n + z_0`. -/
@[simp, grind =] theorem add_iterate_verschiebung_coeff_self (x z : 𝕎 R) (n : ℕ) :
    (x + verschiebung^[n] z).coeff n = x.coeff n + z.coeff 0 := by
  let P := MvPolynomial (Fin 2 × ℕ) ℤ
  let X₀ : 𝕎 P := mk p fun i ↦ MvPolynomial.X (0, i)
  let Z₀ : 𝕎 P := mk p fun i ↦ MvPolynomial.X (1, i)
  have hlt : ∀ i < n, (X₀ + verschiebung^[n] Z₀).coeff i = X₀.coeff i :=
    fun _ hi ↦ add_iterate_verschiebung_coeff_of_lt X₀ Z₀ hi
  have hg1 : ghostComponent n (X₀ + verschiebung^[n] Z₀) =
      ghostComponent n X₀ + (p : P) ^ n * Z₀.coeff 0 := by
    rw [map_add, ghostComponent_iterate_verschiebung]
  rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
    Finset.sum_range_succ, Finset.sum_range_succ, tsub_self, pow_zero, pow_one, pow_one] at hg1
  have hsum : (∑ i ∈ Finset.range n,
      (p : P) ^ i * (X₀ + verschiebung^[n] Z₀).coeff i ^ p ^ (n - i)) =
      ∑ i ∈ Finset.range n, (p : P) ^ i * X₀.coeff i ^ p ^ (n - i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hlt i (Finset.mem_range.mp hi)]
  rw [hsum] at hg1
  have hP : (X₀ + verschiebung^[n] Z₀).coeff n = X₀.coeff n + Z₀.coeff 0 :=
    mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      (by linear_combination hg1)
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    fun ik ↦ if ik.1 = 0 then x.coeff ik.2 else z.coeff ik.2
  have hφX : map φ X₀ = x := ext fun i ↦ by rw [map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, i)
  have hφZ : map φ Z₀ = z := ext fun i ↦ by rw [map_coeff]; exact MvPolynomial.eval₂_X _ _ (1, i)
  have hev := congrArg φ hP
  rwa [← map_coeff, map_add (map φ), hφX,
    Function.Semiconj.iterate_right (map_verschiebung φ) n Z₀, hφZ, map_add,
    ← map_coeff, hφX, ← map_coeff, hφZ] at hev

/-- Multiplying `x` against an `n`-fold Verschiebung `V^n(z)` produces `w_n(x) * z_0` in the `n`-th
Witt coordinate: `(x * V^n(z))_n = ghostComponent n x * z.coeff 0`. -/
@[simp, grind =] theorem mul_iterate_verschiebung_coeff_self (x z : 𝕎 R) (n : ℕ) :
    (x * verschiebung^[n] z).coeff n = ghostComponent n x * z.coeff 0 := by
  have hgf : ∀ (u : 𝕎 R) (k : ℕ), (frobenius^[k] u).coeff 0 = ghostComponent k u := fun u k ↦ by
    have hg0 : ∀ v : 𝕎 R, v.coeff 0 = ghostComponent 0 v := fun v ↦ by simp [ghostComponent_apply]
    rw [hg0]; induction k generalizing u with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, ih, ghostComponent_frobenius]
  have hshift := iterate_verschiebung_coeff (z * frobenius^[n] x) n 0
  rw [zero_add] at hshift
  rw [mul_comm, iterate_verschiebung_mul_left, hshift, mul_coeff_zero, mul_comm, hgf]

private noncomputable def ghostInvApprox (x : 𝕎 R) (invG : ℕ → R) : ℕ → 𝕎 R
  | 0 => 0
  | k + 1 =>
    let s := ghostInvApprox x invG k
    s + verschiebung^[k] (teichmuller p (invG k * ((1 : 𝕎 R).coeff k - (x * s).coeff k)))

private theorem ghostInvApprox_mul_coeff (x : 𝕎 R) (invG : ℕ → R) (k : ℕ)
    (hinv : ∀ j < k, ghostComponent j x * invG j = 1) :
    ∀ i < k, (x * ghostInvApprox x invG k).coeff i = (1 : 𝕎 R).coeff i := by
  induction k with
  | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    set s := ghostInvApprox x invG k
    set yk : R := invG k * ((1 : 𝕎 R).coeff k - (x * s).coeff k)
    change (x * (s + verschiebung^[k] (teichmuller p yk))).coeff i = _
    rw [mul_add]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · rw [mul_comm x (verschiebung^[k] _), iterate_verschiebung_mul_left,
        add_iterate_verschiebung_coeff_of_lt _ _ hik]
      exact ih (fun j hj ↦ hinv j (Nat.lt_succ_of_lt hj)) i hik
    · have hprod : x * verschiebung^[i] (teichmuller p yk) =
          verschiebung^[i] (teichmuller p yk * frobenius^[i] x) := by
        rw [mul_comm, iterate_verschiebung_mul_left]
      have hc0 : (teichmuller p yk * frobenius^[i] x).coeff 0 = ghostComponent i x * yk := by
        have hv0 := iterate_verschiebung_coeff (teichmuller p yk * frobenius^[i] x) i 0
        rw [zero_add] at hv0
        rw [← hv0, ← hprod, mul_iterate_verschiebung_coeff_self, teichmuller_coeff_zero]
      rw [hprod, add_iterate_verschiebung_coeff_self, hc0]
      dsimp only [yk]
      linear_combination ((1 : 𝕎 R).coeff i - (x * s).coeff i) * hinv i (Nat.lt_succ_self i)

private theorem ghostInvApprox_coeff_eq (x : 𝕎 R) (invG : ℕ → R)
    {i k m : ℕ} (hi : i < k) (hkm : k ≤ m) :
    (ghostInvApprox x invG m).coeff i = (ghostInvApprox x invG k).coeff i := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ihm =>
    exact (add_iterate_verschiebung_coeff_of_lt _ _ (lt_of_lt_of_le hi hkm)).trans ihm

private theorem exists_mul_eq_one_truncate_of_ghostComponent {x : 𝕎 R} (n : ℕ)
    (h : ∀ i < n, IsUnit (ghostComponent i x)) :
    ∃ s : 𝕎 R, truncate n (x * s) = 1 := by
  let invG : ℕ → R := fun j ↦ if hj : j < n then ↑(h j hj).unit⁻¹ else 0
  refine ⟨ghostInvApprox x invG n, ?_⟩
  rw [← map_one (truncate (p := p) (R := R) n)]
  refine TruncatedWittVector.ext fun ⟨i, hi⟩ ↦ ?_
  rw [coeff_truncate, coeff_truncate]
  exact ghostInvApprox_mul_coeff x invG n
    (fun j hj ↦ by simp only [invG, dite_eq_left hj]; exact (h j hj).unit.mul_inv) i hi

/-- **Unconditional ghost unit criterion for `WittVector p R`**: over an arbitrary commutative ring
`R`, `x : WittVector p R` is a unit if and only if every ghost component `ghostComponent m x`
(`m : ℕ`) is a unit in `R`. -/
theorem isUnit_iff_forall_isUnit_ghostComponent {x : 𝕎 R} :
    IsUnit x ↔ ∀ m : ℕ, IsUnit (ghostComponent m x) := by
  refine ⟨fun hx m ↦ hx.map (ghostComponent m), fun h ↦ ?_⟩
  let invG : ℕ → R := fun m ↦ ↑(h m).unit⁻¹
  let y : 𝕎 R := mk p fun k ↦ (ghostInvApprox x invG (k + 1)).coeff k
  refine .of_mul_eq_one y (ext fun k ↦ ?_)
  have htrunc : truncate (k + 1) y = truncate (k + 1) (ghostInvApprox x invG (k + 1)) :=
    TruncatedWittVector.ext fun ⟨i, hi⟩ ↦ by
      rw [coeff_truncate, coeff_mk, coeff_truncate]
      exact (ghostInvApprox_coeff_eq x invG (Nat.lt_succ_self i) hi).symm
  have hmul := congrArg (TruncatedWittVector.coeff (Fin.last k))
    (show truncate (k + 1) (x * y) = truncate (k + 1) (x * ghostInvApprox x invG (k + 1)) by
      rw [map_mul, map_mul, htrunc])
  rw [coeff_truncate, coeff_truncate, Fin.val_last] at hmul
  exact hmul.trans (ghostInvApprox_mul_coeff x invG (k + 1) (fun j _ ↦ (h j).unit.mul_inv) k
    (Nat.lt_succ_self k))

private noncomputable def ratNonUnitWitness : 𝕎 ℚ :=
  mk p fun i ↦ if i = 0 then 1 else if i = 1 then -(p : ℚ)⁻¹ else 0

private theorem ratNonUnitWitness_coeff_zero_and_ghostComponent_one :
    (ratNonUnitWitness (p := p)).coeff 0 = 1 ∧
      ghostComponent 1 (ratNonUnitWitness (p := p)) = 0 := by
  refine ⟨rfl, ?_⟩
  rw [ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simp only [pow_zero, tsub_zero, pow_one, one_mul, tsub_self,
    show (ratNonUnitWitness (p := p)).coeff 0 = 1 from rfl,
    show (ratNonUnitWitness (p := p)).coeff 1 = -(p : ℚ)⁻¹ from rfl,
    one_pow, mul_neg, mul_inv_cancel₀ hp0, add_neg_cancel]

/-- Over `ℚ` (where `p` is invertible), there exists `x : WittVector p ℚ` with `IsUnit (x.coeff 0)`
that is not a unit in `WittVector p ℚ`, witnessing sharpness of the Jacobson hypothesis. -/
theorem exists_isUnit_coeff_zero_and_not_isUnit_rat :
    ∃ x : 𝕎 ℚ, IsUnit (x.coeff 0) ∧ ¬ IsUnit x := by
  obtain ⟨hc0, hg1⟩ := ratNonUnitWitness_coeff_zero_and_ghostComponent_one (p := p)
  exact ⟨ratNonUnitWitness, hc0.symm ▸ isUnit_one, fun hx ↦
    not_isUnit_zero (hg1 ▸ isUnit_iff_forall_isUnit_ghostComponent.mp hx 1)⟩
end GhostUnits

end WittVector

namespace TruncatedWittVector

section TruncatedGhostUnits
variable {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- **Unconditional ghost unit criterion for `TruncatedWittVector p n R`**: over an arbitrary
commutative ring `R`, `x : W_n(R)` is a unit if and only if every truncated ghost component
`ghostComponent i x` (`i : Fin n`) is a unit in `R`. -/
theorem isUnit_iff_forall_isUnit_ghostComponent {x : TruncatedWittVector p n R} :
    IsUnit x ↔ ∀ i : Fin n, IsUnit (ghostComponent i x) := by
  refine ⟨fun hx i ↦ hx.map (ghostComponent i), fun h ↦ ?_⟩
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n R x
  obtain ⟨s, hs⟩ := WittVector.exists_mul_eq_one_truncate_of_ghostComponent (x := w) n
    fun i hi ↦ by simpa only [ghostComponent_wittVector_truncate] using h ⟨i, hi⟩
  exact .of_mul_eq_one (WittVector.truncate n s) (by rw [← map_mul, hs])

/-- **Jacobson unit criterion for `TruncatedWittVector p n R`**: when `(p : R)` lies in the Jacobson
radical `Ideal.jacobson ⊥` and `n ≠ 0`, `x : W_n(R)` is a unit if and only if `x.coeff 0` is a unit
in `R`. -/
theorem isUnit_iff_isUnit_coeff_zero_of_mem_jacobson [NeZero n]
    (hpJ : (p : R) ∈ Ideal.jacobson ⊥) {x : TruncatedWittVector p n R} :
    IsUnit x ↔ IsUnit (x.coeff 0) := by
  refine ⟨fun hx ↦ by simpa only [constantCoeff_apply] using hx.map (constantCoeff (p := p)),
    fun hx0 ↦ ?_⟩
  obtain ⟨w, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [WittVector.coeff_truncate, Fin.val_zero] at hx0
  exact ((WittVector.isUnit_iff_isUnit_coeff_zero_of_mem_jacobson hpJ).mpr hx0).map
    (WittVector.truncate n)

/-- **Characteristic-`p` unit criterion for `TruncatedWittVector p n R`**: for `n ≠ 0` and
`[CharP R p]`, `x : W_n(R)` is a unit if and only if `x.coeff 0` is a unit in `R`. -/
theorem isUnit_iff_isUnit_coeff_zero [NeZero n] [CharP R p] {x : TruncatedWittVector p n R} :
    IsUnit x ↔ IsUnit (x.coeff 0) :=
  isUnit_iff_isUnit_coeff_zero_of_mem_jacobson (by rw [CharP.cast_eq_zero]; exact Ideal.zero_mem _)

/-- Over `ℚ` (where `p` is invertible), there exists `x : TruncatedWittVector p 2 ℚ` with
`IsUnit (x.coeff 0)` that is not a unit in `W₂(ℚ)`, witnessing sharpness of the Jacobson
hypothesis. -/
theorem exists_isUnit_coeff_zero_and_not_isUnit_rat :
    ∃ x : TruncatedWittVector p 2 ℚ, IsUnit (x.coeff 0) ∧ ¬ IsUnit x := by
  obtain ⟨hc0, hg1⟩ := WittVector.ratNonUnitWitness_coeff_zero_and_ghostComponent_one (p := p)
  refine ⟨WittVector.truncate 2 WittVector.ratNonUnitWitness,
    by rw [WittVector.coeff_truncate, Fin.val_zero, hc0]; exact isUnit_one, fun hx ↦ ?_⟩
  have h1 := isUnit_iff_forall_isUnit_ghostComponent.mp hx 1
  rw [ghostComponent_wittVector_truncate, Fin.val_one, hg1] at h1
  exact not_isUnit_zero h1
end TruncatedGhostUnits

end TruncatedWittVector

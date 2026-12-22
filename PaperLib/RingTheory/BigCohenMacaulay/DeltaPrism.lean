module

public import PaperLib.AlgebraicGeometry.Prismatization.WittCofree
public import PaperLib.RingTheory.WittVector.Truncated

/-!
# Prismatic `δ`-Ring Equations on Polynomial Rings

This module equips `MvPolynomial ℕ W` with the canonical `δ`-ring structure extending a base
`δ`-ring `W` with `δ(X n) = X (n + 1)`, proves that any Witt vector with vanishing `δ` is a
Teichmüller lift, and derives the inductive mod-`p` structural decomposition of the prismatic
equations `E_n := δ^[n+1](gLift + ξ X₀)` used in the Bhatt–Scholze proof of André's Lemma.

## Main declarations

- `DirectSummand.mvPolyDeltaRing`: canonical `DeltaRing p (MvPolynomial ℕ W)`.
- `DirectSummand.wittVector_eq_teichmuller_of_delta_eq_zero`: `δ y = 0` implies `y = [y.coeff 0]`.
- `DirectSummand.prismEq`: the prismatic equations `E_n` in `MvPolynomial ℕ W`.
- `DirectSummand.prismEqModP_decomp`: mod-`p` structural decomposition of `E_n`.
-/

@[expose] public section

open Ideal MvPolynomial

universe u
open scoped DeltaRing

namespace DirectSummand

/-! ### Section 1: `δ`-Ring Structure on `MvPolynomial ℕ W` and Witt-Delta Vanishing -/

section DeltaMvPoly

variable {p : ℕ} [Fact p.Prime] {W : Type u} [CommRing W] [DeltaRing p W]

/-- Canonical `W₂`-section on `MvPolynomial ℕ W` sending `C w ↦ (C w, C (δ w))` and
`X n ↦ (X n, X (n + 1))`. -/
noncomputable def mvPolyDeltaSection :
    MvPolynomial ℕ W →+* TruncatedWittVector p 2 (MvPolynomial ℕ W) :=
  MvPolynomial.eval₂Hom
    ((TruncatedWittVector.map (p := p) (n := 2) (MvPolynomial.C : W →+* MvPolynomial ℕ W)).comp
      (DeltaRing.wittTwoSection p W))
    fun n ↦ TruncatedWittVector.mk p fun i ↦
      if i = 0 then MvPolynomial.X n else MvPolynomial.X (n + 1)

@[simp]
lemma mvPolyDeltaSection_coeff_zero (f : MvPolynomial ℕ W) :
    (mvPolyDeltaSection (p := p) f).coeff 0 = f := by
  let ψ : MvPolynomial ℕ W →+* MvPolynomial ℕ W :=
    TruncatedWittVector.constantCoeff.comp (mvPolyDeltaSection (p := p))
  have hψ : ψ = RingHom.id (MvPolynomial ℕ W) := by
    apply MvPolynomial.ringHom_ext
    · intro w
      simp only [ψ, RingHom.comp_apply, RingHom.id_apply, TruncatedWittVector.constantCoeff_apply,
        mvPolyDeltaSection, MvPolynomial.eval₂Hom_C, TruncatedWittVector.map_coeff,
        DeltaRing.wittTwoSection_coeff_zero]
    · intro n
      simp only [ψ, RingHom.comp_apply, RingHom.id_apply, TruncatedWittVector.constantCoeff_apply,
        mvPolyDeltaSection, MvPolynomial.eval₂Hom_X', TruncatedWittVector.coeff_mk]
      simp
  simpa only [ψ, RingHom.comp_apply, RingHom.id_apply,
    TruncatedWittVector.constantCoeff_apply] using RingHom.congr_fun hψ f

/-- Canonical `δ`-ring structure on `MvPolynomial ℕ W` extending `DeltaRing p W` with
`δ(X n) = X (n + 1)`. -/
@[instance_reducible]
noncomputable def mvPolyDeltaRing : DeltaRing p (MvPolynomial ℕ W) :=
  DeltaRing.ofWittTwoSection p (mvPolyDeltaSection (p := p))
    (mvPolyDeltaSection_coeff_zero (p := p))

lemma mvPolyDelta_C (w : W) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.delta p (MvPolynomial.C w : MvPolynomial ℕ W) =
      MvPolynomial.C (DeltaRing.delta p w) := by
  let _ := mvPolyDeltaRing (p := p) (W := W)
  change (mvPolyDeltaSection (p := p) (MvPolynomial.C w)).coeff 1 =
    MvPolynomial.C (DeltaRing.delta p w)
  simp only [mvPolyDeltaSection, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    TruncatedWittVector.map_coeff, DeltaRing.wittTwoSection_coeff_one]

lemma mvPolyDelta_X (n : ℕ) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.delta p (MvPolynomial.X n : MvPolynomial ℕ W) = MvPolynomial.X (n + 1) := by
  let _ := mvPolyDeltaRing (p := p) (W := W)
  change (mvPolyDeltaSection (p := p) (MvPolynomial.X n)).coeff 1 = MvPolynomial.X (n + 1)
  simp [mvPolyDeltaSection]

lemma mvPoly_frobeniusLift_C (w : W) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.frobeniusLift p (MvPolynomial.C w : MvPolynomial ℕ W) =
      MvPolynomial.C (DeltaRing.frobeniusLift p w) := by
  dsimp only
  let _ := mvPolyDeltaRing (p := p) (W := W)
  rw [DeltaRing.frobeniusLift_apply, mvPolyDelta_C, DeltaRing.frobeniusLift_apply,
    map_add, map_pow, map_mul, map_natCast]

private lemma vars_natCast_subset {R : Type*} [CommRing R] (k : ℕ) (s : Finset ℕ) :
    ((k : MvPolynomial ℕ R)).vars ⊆ s := by
  rw [← map_natCast MvPolynomial.C, MvPolynomial.vars_C]
  exact Finset.empty_subset _

private lemma vars_sub_subset_finset {R : Type*} [CommRing R] {s : Finset ℕ}
    {a b : MvPolynomial ℕ R} (ha : a.vars ⊆ s) (hb : b.vars ⊆ s) : (a - b).vars ⊆ s := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.vars_add_subset a (-b)).trans
    (Finset.union_subset ha (by simpa only [MvPolynomial.vars_neg] using hb))

private lemma vars_X_subset_finset {R : Type*} [CommRing R] {i : ℕ} {s : Finset ℕ} (hi : i ∈ s) :
    (MvPolynomial.X i : MvPolynomial ℕ R).vars ⊆ s := by
  intro j hj
  obtain ⟨d, hd, hjd⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp hj
  rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h
  · subst h
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hjd
    split_ifs at hjd with hji
    · exact hji ▸ hi
    · exact (hjd rfl).elim
  · exact (hd rfl).elim

omit [Fact p.Prime] in
lemma vars_carry_subset {R : Type*} [CommRing R] {s : Finset ℕ} {f g : MvPolynomial ℕ R}
    (hf : f.vars ⊆ s) (hg : g.vars ⊆ s) : (DeltaRing.carry p f g).vars ⊆ s := by
  rw [DeltaRing.carry_def]
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  rw [Finset.biUnion_subset]
  intro i _
  refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
  · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · exact vars_natCast_subset _ _
    · exact (MvPolynomial.vars_pow f i).trans hf
  · exact (MvPolynomial.vars_pow g (p - i)).trans hg

lemma vars_delta_subset :
    ∀ {n : ℕ} {f : MvPolynomial ℕ W}, f.vars ⊆ Finset.range n →
      let _ := mvPolyDeltaRing (p := p) (W := W)
      (DeltaRing.delta p f).vars ⊆ Finset.range (n + 1) := by
  dsimp only
  let _ := mvPolyDeltaRing (p := p) (W := W)
  intro n f hf
  classical
  let Rsub : Subring (MvPolynomial ℕ W) :=
    { carrier := {g | g.vars ⊆ Finset.range n ∧ (DeltaRing.delta p g).vars ⊆ Finset.range (n + 1)}
      zero_mem' := by
        refine ⟨by simp, ?_⟩
        rw [DeltaRing.delta_zero]
        simp
      one_mem' := by
        refine ⟨by simp, ?_⟩
        rw [DeltaRing.delta_one]
        simp
      add_mem' := fun {a b} ha hb ↦ by
        refine ⟨(MvPolynomial.vars_add_subset a b).trans (Finset.union_subset ha.1 hb.1), ?_⟩
        rw [DeltaRing.delta_add]
        have hsub1 : (DeltaRing.delta p a + DeltaRing.delta p b).vars ⊆ Finset.range (n + 1) :=
          (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ha.2 hb.2)
        have hcarry : (DeltaRing.carry p a b).vars ⊆ Finset.range (n + 1) :=
          (vars_carry_subset ha.1 hb.1).trans (Finset.range_mono (Nat.le_succ n))
        exact vars_sub_subset_finset hsub1 hcarry
      neg_mem' := fun {a} ha ↦ by
        refine ⟨by simpa only [MvPolynomial.vars_neg] using ha.1, ?_⟩
        rw [DeltaRing.delta_neg]
        have hneg : (-a).vars ⊆ Finset.range n := by simpa only [MvPolynomial.vars_neg] using ha.1
        have hcarry : (DeltaRing.carry p a (-a)).vars ⊆ Finset.range (n + 1) :=
          (vars_carry_subset ha.1 hneg).trans (Finset.range_mono (Nat.le_succ n))
        exact vars_sub_subset_finset hcarry ha.2
      mul_mem' := fun {a b} ha hb ↦ by
        refine ⟨(MvPolynomial.vars_mul a b).trans (Finset.union_subset ha.1 hb.1), ?_⟩
        rw [DeltaRing.delta_mul]
        have h1 : (a ^ p * DeltaRing.delta p b).vars ⊆ Finset.range (n + 1) :=
          (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
            ((MvPolynomial.vars_pow a p).trans (ha.1.trans (Finset.range_mono (Nat.le_succ n))))
            hb.2)
        have h2 : (b ^ p * DeltaRing.delta p a).vars ⊆ Finset.range (n + 1) :=
          (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
            ((MvPolynomial.vars_pow b p).trans (hb.1.trans (Finset.range_mono (Nat.le_succ n))))
            ha.2)
        have h3 : ((p : MvPolynomial ℕ W) * DeltaRing.delta p a *
            DeltaRing.delta p b).vars ⊆ Finset.range (n + 1) :=
          (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
            ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset
              (vars_natCast_subset _ _) ha.2))
            hb.2)
        exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset h1 h2)) h3) }
  have hf_mem : f ∈ Rsub := by
    rw [f.as_sum]
    refine sum_mem fun m hm ↦ ?_
    rw [MvPolynomial.monomial_eq]
    refine Rsub.mul_mem ?_ ?_
    · refine ⟨by simp, ?_⟩
      rw [mvPolyDelta_C]
      simp
    · rw [Finsupp.prod]
      refine prod_mem fun i hi ↦ ?_
      refine Rsub.pow_mem ?_ (m i)
      have hin : i < n :=
        Finset.mem_range.mp (hf ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
      refine ⟨vars_X_subset_finset (Finset.mem_range.mpr hin), ?_⟩
      rw [mvPolyDelta_X]
      exact vars_X_subset_finset (Finset.mem_range.mpr (Nat.succ_lt_succ hin))
  exact hf_mem.2

/-- In any `δ`-ring `A`, `δ(x ^ p)` is explicitly divisible by `p` as a polynomial in `x` and
`δ(x)`. -/
lemma delta_pow_p_eq_p_mul {A : Type*} [CommRing A] [DeltaRing p A] (x : A) :
    DeltaRing.delta p (x ^ p) =
      (p : A) * ((∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : A) * (x ^ p) ^ i *
        (p : A) ^ (p - i - 1) * DeltaRing.delta p x ^ (p - i)) +
        (p : A) ^ (p - 2) * DeltaRing.delta p x ^ p) := by
  have hp : p.Prime := Fact.out
  let ev : FreeDeltaRing p Unit →δ[p] A := FreeDeltaRing.liftEquiv.symm fun _ ↦ x
  let X0 : FreeDeltaRing p Unit := FreeDeltaRing.of p ()
  have hreg : IsSMulRegular (FreeDeltaRing p Unit) (p : FreeDeltaRing p Unit) := fun _ _ h ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by simpa only [smul_eq_mul] using h)
  have hfree : DeltaRing.delta p (X0 ^ p) =
      (p : FreeDeltaRing p Unit) *
        ((∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : FreeDeltaRing p Unit) * (X0 ^ p) ^ i *
          (p : FreeDeltaRing p Unit) ^ (p - i - 1) * DeltaRing.delta p X0 ^ (p - i)) +
          (p : FreeDeltaRing p Unit) ^ (p - 2) * DeltaRing.delta p X0 ^ p) := by
    refine hreg ?_
    simp only [smul_eq_mul]
    have h1 : DeltaRing.frobeniusLift p (X0 ^ p) = (X0 ^ p) ^ p +
        (p : FreeDeltaRing p Unit) * DeltaRing.delta p (X0 ^ p) :=
      DeltaRing.frobeniusLift_apply (p := p) (X0 ^ p)
    have h2 : DeltaRing.frobeniusLift p (X0 ^ p) =
        (X0 ^ p + (p : FreeDeltaRing p Unit) * DeltaRing.delta p X0) ^ p := by
      rw [map_pow, DeltaRing.frobeniusLift_apply]
    rw [DeltaRing.add_pow_eq_add_pow_add_p_mul_carry] at h2
    have hcarry : DeltaRing.carry p (X0 ^ p) ((p : FreeDeltaRing p Unit) * DeltaRing.delta p X0) =
        (p : FreeDeltaRing p Unit) * ∑ i ∈ Finset.Ioo 0 p,
          ((p.choose i / p : ℕ) : FreeDeltaRing p Unit) * (X0 ^ p) ^ i *
          (p : FreeDeltaRing p Unit) ^ (p - i - 1) * DeltaRing.delta p X0 ^ (p - i) := by
      rw [DeltaRing.carry_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hip : 1 ≤ p - i := Nat.sub_pos_of_lt (Finset.mem_Ioo.mp hi).2
      have hpow : (p : FreeDeltaRing p Unit) ^ (p - i) =
          (p : FreeDeltaRing p Unit) * (p : FreeDeltaRing p Unit) ^ (p - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hip]
      rw [mul_pow, hpow]
      ring
    have hpow2 : (p : FreeDeltaRing p Unit) ^ p =
        (p : FreeDeltaRing p Unit) * ((p : FreeDeltaRing p Unit) *
          (p : FreeDeltaRing p Unit) ^ (p - 2)) := by
      have h2le := hp.two_le
      calc (p : FreeDeltaRing p Unit) ^ p
          = (p : FreeDeltaRing p Unit) ^ ((p - 2) + 2) := by congr 1; omega
        _ = (p : FreeDeltaRing p Unit) ^ (p - 2) * (p : FreeDeltaRing p Unit) ^ 2 := pow_add _ _ _
        _ = _ := by ring
    have h3 : ((p : FreeDeltaRing p Unit) * DeltaRing.delta p X0) ^ p =
        (p : FreeDeltaRing p Unit) * ((p : FreeDeltaRing p Unit) *
          ((p : FreeDeltaRing p Unit) ^ (p - 2) * DeltaRing.delta p X0 ^ p)) := by
      rw [mul_pow, hpow2]; ring
    linear_combination h1.symm.trans h2 + h3 + (p : FreeDeltaRing p Unit) * hcarry
  have hev := congrArg ev hfree
  simpa only [ev, X0, ev.map_delta, map_pow, map_mul, map_natCast, map_add, map_sum,
    FreeDeltaRing.liftEquiv_symm_apply_of] using hev

/-- If all iterated `δ`-derivatives of `y : WittVector p S` have zero zeroth coordinate, then
`y = 0`. -/
lemma wittVector_eq_zero_of_iterate_delta_coeff_zero {S : Type*} [CommRing S]
    {y : WittVector p S} (hy : ∀ k : ℕ, ((DeltaRing.delta p)^[k] y).coeff 0 = 0) : y = 0 := by
  let f₁ : FreeDeltaRing p Unit →δ[p] WittVector p S := FreeDeltaRing.liftEquiv.symm fun _ ↦ y
  let f₂ : FreeDeltaRing p Unit →δ[p] WittVector p S := FreeDeltaRing.liftEquiv.symm fun _ ↦ 0
  have hzero : ∀ k : ℕ, (DeltaRing.delta p)^[k] (0 : WittVector p S) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, DeltaRing.delta_zero]
  have hcomp : (WittVector.constantCoeff (p := p) (R := S)).comp f₁.toRingHom =
      (WittVector.constantCoeff (p := p) (R := S)).comp f₂.toRingHom := by
    apply (MvPolynomial.homEquiv (σ := Unit × ℕ) (S := S)).injective
    funext ⟨u, k⟩
    change (f₁ (FreeDeltaRing.jet p u k)).coeff 0 = (f₂ (FreeDeltaRing.jet p u k)).coeff 0
    rw [FreeDeltaRing.liftEquiv_symm_apply_jet, FreeDeltaRing.liftEquiv_symm_apply_jet, hy k,
      hzero k]
    simp
  have heq : f₁ = f₂ := by
    rw [← WittVector.deltaLift_constantCoeff_comp f₁, hcomp,
      WittVector.deltaLift_constantCoeff_comp f₂]
  have h0 := congrArg (fun φ : FreeDeltaRing p Unit →δ[p] WittVector p S ↦
    φ (FreeDeltaRing.of p ())) heq
  simpa only [f₁, f₂, FreeDeltaRing.liftEquiv_symm_apply_of] using h0

/-- In `WittVector p S`, `δ([s]) = 0` for every Teichmüller lift `[s]`. -/
lemma wittDelta_teichmuller {S : Type*} [CommRing S] (s : S) :
    DeltaRing.delta p (WittVector.teichmuller p s) = 0 := by
  rw [WittVector.delta_eq_wittDelta, WittVector.wittDelta_def]
  have hu : (WittVector.mk p fun n ↦ (WittVector.teichmuller p s).coeff (n + 1)) = 0 := by
    ext n
    simp [WittVector.teichmuller_coeff_pos p s (n + 1) (Nat.succ_pos n)]
  dsimp only
  rw [hu, zero_pow (Fact.out : p.Prime).ne_zero, map_zero, mul_zero, sub_zero,
    DeltaRing.carry_zero_right, sub_zero]

/-- Any Witt vector `y : WittVector p S` with `DeltaRing.delta p y = 0` equals the Teichmüller
lift `[y.coeff 0]`. -/
theorem wittVector_eq_teichmuller_of_delta_eq_zero {S : Type*} [CommRing S]
    {y : WittVector p S} (hy : DeltaRing.delta p y = 0) :
    y = WittVector.teichmuller p (y.coeff 0) := by
  let f₁ : FreeDeltaRing p Unit →δ[p] WittVector p S := FreeDeltaRing.liftEquiv.symm fun _ ↦ y
  let f₂ : FreeDeltaRing p Unit →δ[p] WittVector p S :=
    FreeDeltaRing.liftEquiv.symm fun _ ↦ WittVector.teichmuller p (y.coeff 0)
  have hcomp : (WittVector.constantCoeff (p := p) (R := S)).comp f₁.toRingHom =
      (WittVector.constantCoeff (p := p) (R := S)).comp f₂.toRingHom := by
    apply (MvPolynomial.homEquiv (σ := Unit × ℕ) (S := S)).injective
    funext ⟨u, k⟩
    change (f₁ (FreeDeltaRing.jet p u k)).coeff 0 = (f₂ (FreeDeltaRing.jet p u k)).coeff 0
    rw [FreeDeltaRing.liftEquiv_symm_apply_jet, FreeDeltaRing.liftEquiv_symm_apply_jet]
    cases k with
    | zero => simp
    | succ k =>
      have hiter_zero : ∀ {z : WittVector p S}, DeltaRing.delta p z = 0 →
          (DeltaRing.delta p)^[k + 1] z = 0 := by
        intro z hz
        rw [Function.iterate_succ_apply, hz]
        clear hz z
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, DeltaRing.delta_zero]
      rw [hiter_zero hy, hiter_zero (wittDelta_teichmuller (p := p) (y.coeff 0))]
  have heq : f₁ = f₂ := by
    rw [← WittVector.deltaLift_constantCoeff_comp f₁, hcomp,
      WittVector.deltaLift_constantCoeff_comp f₂]
  have h0 := congrArg (fun φ : FreeDeltaRing p Unit →δ[p] WittVector p S ↦
    φ (FreeDeltaRing.of p ())) heq
  simpa only [f₁, f₂, FreeDeltaRing.liftEquiv_symm_apply_of] using h0

end DeltaMvPoly

/-! ### Section 2: Prismatic Equations `E_n` and Mod-`p` Structure -/

section PrismEquations

variable {p : ℕ} [Fact p.Prime] {W : Type u} [CommRing W] [DeltaRing p W]

/-- The sequence of prismatic equations `E_n := δ^[n+1](C gLift + C ξ * X 0)` in
`MvPolynomial ℕ W`. -/
noncomputable def prismEq (ξ gLift : W) : ℕ → MvPolynomial ℕ W
  | 0 => let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.delta p (MvPolynomial.C gLift + MvPolynomial.C ξ * MvPolynomial.X 0)
  | n + 1 => let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.delta p (prismEq ξ gLift n)

lemma prismEq_succ (ξ gLift : W) (n : ℕ) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    prismEq (p := p) ξ gLift (n + 1) = DeltaRing.delta p (prismEq (p := p) ξ gLift n) := rfl

lemma prismEq_eq_iterate_delta (ξ gLift : W) (n : ℕ) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    prismEq (p := p) ξ gLift n =
      (DeltaRing.delta p)^[n] (prismEq (p := p) ξ gLift 0) := by
  dsimp only
  let _ := mvPolyDeltaRing (p := p) (W := W)
  induction n with
  | zero => rfl
  | succ n ih => rw [prismEq_succ, ih, Function.iterate_succ_apply']

omit [Fact p.Prime] in
private lemma carry_mul_left_div {R : Type*} [CommRing R] (c a b : MvPolynomial ℕ R) :
    ∃ q : MvPolynomial ℕ R, DeltaRing.carry p (c * a) b = c * q ∧
      q.vars ⊆ c.vars ∪ a.vars ∪ b.vars := by
  classical
  refine ⟨∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : MvPolynomial ℕ R) *
      (c ^ (i - 1) * a ^ i) * b ^ (p - i), ?_, ?_⟩
  · rw [DeltaRing.carry_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ioo.mp hi).1
    have hpow : c ^ i = c * c ^ (i - 1) := by rw [← pow_succ', Nat.sub_add_cancel hi1]
    rw [mul_pow, hpow]
    ring
  · refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    rw [Finset.biUnion_subset]
    intro i _
    refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · exact vars_natCast_subset _ _
      · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
        · exact (MvPolynomial.vars_pow c _).trans (Finset.subset_union_left.trans
            Finset.subset_union_left)
        · exact (MvPolynomial.vars_pow a _).trans (Finset.subset_union_right.trans
            Finset.subset_union_left)
    · exact (MvPolynomial.vars_pow b _).trans Finset.subset_union_right

private lemma iterate_frobeniusLift_mem_span (ξ : W) :
    ∀ m : ℕ, ∃ a b : W, (DeltaRing.frobeniusLift p)^[m] ξ = ξ * a + (p : W) * b
  | 0 => ⟨1, 0, by simp⟩
  | m + 1 => by
    obtain ⟨a, b, hm⟩ := iterate_frobeniusLift_mem_span ξ m
    rw [Function.iterate_succ_apply', DeltaRing.frobeniusLift_apply]
    have hp := (Fact.out : p.Prime).pos
    have hpow : ((DeltaRing.frobeniusLift p)^[m] ξ) ^ p =
        ((DeltaRing.frobeniusLift p)^[m] ξ) * ((DeltaRing.frobeniusLift p)^[m] ξ) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    refine ⟨a * ((DeltaRing.frobeniusLift p)^[m] ξ) ^ (p - 1),
      b * ((DeltaRing.frobeniusLift p)^[m] ξ) ^ (p - 1) +
        DeltaRing.delta p ((DeltaRing.frobeniusLift p)^[m] ξ), ?_⟩
    rw [hpow, hm]
    ring

private lemma iterate_frobeniusLift_delta (w : W) :
    ∀ n : ℕ, DeltaRing.delta p ((DeltaRing.frobeniusLift p)^[n] w) =
      (DeltaRing.frobeniusLift p)^[n] (DeltaRing.delta p w)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← DeltaRing.frobeniusLift_delta,
      iterate_frobeniusLift_delta w n, Function.iterate_succ_apply']

/-- Inductive structural decomposition of `prismEq ξ gLift n` in `MvPolynomial ℕ W`. -/
lemma prismEq_decomp (ξ gLift : W) :
    ∀ n : ℕ, ∃ C_n B_n A_n : MvPolynomial ℕ W,
      C_n.vars ⊆ Finset.range n ∧
      B_n.vars ⊆ Finset.range (n + 1) ∧
      A_n.vars ⊆ Finset.range (n + 1) ∧
      prismEq (p := p) ξ gLift n =
        MvPolynomial.C ((DeltaRing.frobeniusLift p)^[n + 1] ξ) * MvPolynomial.X (n + 1) +
        MvPolynomial.C ((DeltaRing.frobeniusLift p)^[n] (DeltaRing.delta p ξ)) *
          MvPolynomial.X n ^ p +
        C_n + MvPolynomial.C ξ * B_n + (p : MvPolynomial ℕ W) * A_n := by
  let _ := mvPolyDeltaRing (p := p) (W := W)
  have hp : p.Prime := Fact.out
  intro n
  induction n with
  | zero =>
    obtain ⟨q, hq_eq, hq_vars⟩ := carry_mul_left_div (p := p)
      (MvPolynomial.C ξ) (MvPolynomial.X 0) (MvPolynomial.C gLift)
    have hq_sub : q.vars ⊆ Finset.range 1 := by
      refine hq_vars.trans (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
      · simp
      · exact vars_X_subset_finset (by simp)
      · simp
    refine ⟨MvPolynomial.C (DeltaRing.delta p gLift), -q, 0, by simp, by simpa using hq_sub,
      by simp, ?_⟩
    change DeltaRing.delta p (MvPolynomial.C gLift + MvPolynomial.C ξ * MvPolynomial.X 0) = _
    rw [DeltaRing.delta_add, mvPolyDelta_C, DeltaRing.delta_mul, mvPolyDelta_C, mvPolyDelta_X,
      DeltaRing.carry_comm, hq_eq, Function.iterate_one, Function.iterate_zero_apply,
      DeltaRing.frobeniusLift_apply, map_add, map_pow, map_mul, map_natCast]
    ring
  | succ n ih =>
    obtain ⟨C_n, B_n, A_n, hC_vars, hB_vars, hA_vars, hEn⟩ := ih
    let φξ : W := (DeltaRing.frobeniusLift p)^[n + 1] ξ
    let v_n : W := (DeltaRing.frobeniusLift p)^[n] (DeltaRing.delta p ξ)
    let R_n : MvPolynomial ℕ W :=
      MvPolynomial.C v_n * MvPolynomial.X n ^ p + C_n + MvPolynomial.C ξ * B_n +
        (p : MvPolynomial ℕ W) * A_n
    have hXn_sub : (MvPolynomial.X n : MvPolynomial ℕ W).vars ⊆ Finset.range (n + 1) :=
      vars_X_subset_finset (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hR_vars : R_n.vars ⊆ Finset.range (n + 1) := by
      have h1 : (MvPolynomial.C v_n * MvPolynomial.X n ^ p).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp)
          ((MvPolynomial.vars_pow _ _).trans hXn_sub))
      have h2 : C_n.vars ⊆ Finset.range (n + 1) :=
        hC_vars.trans (Finset.range_mono (Nat.le_succ n))
      have h3 : (MvPolynomial.C ξ * B_n).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hB_vars)
      have h4 : ((p : MvPolynomial ℕ W) * A_n).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          (vars_natCast_subset _ _) hA_vars)
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
        ((MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset h1 h2)) h3)) h4)
    -- Step A: `carry p (C φξ * X (n+1)) R_n` splits into `C ξ * _ + p * _`
    obtain ⟨q₀, hq₀_eq, hq₀_vars⟩ := carry_mul_left_div (p := p)
      (MvPolynomial.C φξ) (MvPolynomial.X (n + 1)) R_n
    have hq₀_sub : q₀.vars ⊆ Finset.range (n + 2) := by
      refine hq₀_vars.trans (Finset.union_subset (Finset.union_subset (by simp) ?_) ?_)
      · exact vars_X_subset_finset (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))
      · exact hR_vars.trans (Finset.range_mono (Nat.le_succ (n + 1)))
    obtain ⟨a_ξ, b_ξ, hφξ_span⟩ := iterate_frobeniusLift_mem_span (p := p) ξ (n + 1)
    have hφξ_span' : φξ = ξ * a_ξ + (p : W) * b_ξ := hφξ_span
    -- Step B: `δ(X n ^ p) = p * D_n` with `D_n.vars ⊆ range (n + 2)`
    let D_n : MvPolynomial ℕ W :=
      (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : MvPolynomial ℕ W) *
        (MvPolynomial.X n ^ p) ^ i * (p : MvPolynomial ℕ W) ^ (p - i - 1) *
        (DeltaRing.delta p (MvPolynomial.X n)) ^ (p - i)) +
        (p : MvPolynomial ℕ W) ^ (p - 2) * (DeltaRing.delta p (MvPolynomial.X n)) ^ p
    have hD_eq : DeltaRing.delta p ((MvPolynomial.X n : MvPolynomial ℕ W) ^ p) =
        (p : MvPolynomial ℕ W) * D_n := delta_pow_p_eq_p_mul (p := p) (MvPolynomial.X n)
    have hD_vars : D_n.vars ⊆ Finset.range (n + 2) := by
      have hXn : (MvPolynomial.X n : MvPolynomial ℕ W).vars ⊆ Finset.range (n + 2) :=
        hXn_sub.trans (Finset.range_mono (Nat.le_succ (n + 1)))
      have hdXn : (DeltaRing.delta p (MvPolynomial.X n : MvPolynomial ℕ W)).vars ⊆
          Finset.range (n + 2) := by
        rw [mvPolyDelta_X]
        exact vars_X_subset_finset (Finset.mem_range.mpr (by omega))
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · refine (MvPolynomial.vars_sum_subset _ _).trans ?_
        rw [Finset.biUnion_subset]
        intro i _
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_
          ((MvPolynomial.vars_pow _ _).trans hdXn))
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_
          ((MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _)))
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          (vars_natCast_subset _ _)
          ((MvPolynomial.vars_pow _ _).trans ((MvPolynomial.vars_pow _ _).trans hXn)))
      · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _))
          ((MvPolynomial.vars_pow _ _).trans hdXn))
    -- Step C: collect `C_{n+1}`, `B_{n+1}`, `A_{n+1}`
    let T₁ : MvPolynomial ℕ W := MvPolynomial.C v_n * MvPolynomial.X n ^ p
    let T₂ : MvPolynomial ℕ W := C_n
    let T₃ : MvPolynomial ℕ W := MvPolynomial.C ξ * B_n
    let T₄ : MvPolynomial ℕ W := (p : MvPolynomial ℕ W) * A_n
    have hT₁_v : T₁.vars ⊆ Finset.range (n + 1) :=
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp)
        ((MvPolynomial.vars_pow _ _).trans hXn_sub))
    have hT₂_v : T₂.vars ⊆ Finset.range (n + 1) :=
      hC_vars.trans (Finset.range_mono (Nat.le_succ n))
    have hT₃_v : T₃.vars ⊆ Finset.range (n + 1) :=
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hB_vars)
    have hT₄_v : T₄.vars ⊆ Finset.range (n + 1) :=
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
        (vars_natCast_subset _ _) hA_vars)
    let C_next : MvPolynomial ℕ W :=
      (MvPolynomial.X n ^ p) ^ p * MvPolynomial.C (DeltaRing.delta p v_n) +
      DeltaRing.delta p C_n +
      B_n ^ p * MvPolynomial.C (DeltaRing.delta p ξ) +
      A_n ^ p -
      DeltaRing.carry p T₁ T₂ -
      DeltaRing.carry p (T₁ + T₂) T₃ -
      DeltaRing.carry p (T₁ + T₂ + T₃) T₄
    let B_next : MvPolynomial ℕ W :=
      MvPolynomial.C ξ ^ (p - 1) * DeltaRing.delta p B_n - MvPolynomial.C a_ξ * q₀
    let A_next : MvPolynomial ℕ W :=
      (MvPolynomial.C v_n ^ p + (p : MvPolynomial ℕ W) * MvPolynomial.C (DeltaRing.delta p v_n)) *
        D_n +
      MvPolynomial.C (DeltaRing.delta p ξ) * DeltaRing.delta p B_n +
      ((p : MvPolynomial ℕ W) ^ (p - 1) + DeltaRing.delta p (p : MvPolynomial ℕ W)) *
        DeltaRing.delta p A_n -
      (p : MvPolynomial ℕ W) ^ (p - 2) * A_n ^ p -
      MvPolynomial.C b_ξ * q₀
    have hC_next_vars : C_next.vars ⊆ Finset.range (n + 1) := by
      have hsub1 : ((MvPolynomial.X n ^ p) ^ p *
          MvPolynomial.C (DeltaRing.delta p v_n)).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_pow _ _).trans ((MvPolynomial.vars_pow _ _).trans hXn_sub))
          (by simp))
      have hsub2 : (DeltaRing.delta p C_n).vars ⊆ Finset.range (n + 1) :=
        vars_delta_subset (p := p) hC_vars
      have hsub3 : (B_n ^ p * MvPolynomial.C (DeltaRing.delta p ξ)).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_pow _ _).trans hB_vars) (by simp))
      have hsub4 : (A_n ^ p).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_pow _ _).trans hA_vars
      have hc1 : (DeltaRing.carry p T₁ T₂).vars ⊆ Finset.range (n + 1) :=
        vars_carry_subset hT₁_v hT₂_v
      have hT12_v : (T₁ + T₂).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hT₁_v hT₂_v)
      have hc2 : (DeltaRing.carry p (T₁ + T₂) T₃).vars ⊆ Finset.range (n + 1) :=
        vars_carry_subset hT12_v hT₃_v
      have hT123_v : (T₁ + T₂ + T₃).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hT12_v hT₃_v)
      have hc3 : (DeltaRing.carry p (T₁ + T₂ + T₃) T₄).vars ⊆ Finset.range (n + 1) :=
        vars_carry_subset hT123_v hT₄_v
      refine vars_sub_subset_finset ?_ hc3
      refine vars_sub_subset_finset ?_ hc2
      refine vars_sub_subset_finset ?_ hc1
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ hsub4)
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ hsub3)
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hsub1 hsub2)
    have hB_next_vars : B_next.vars ⊆ Finset.range (n + 2) := by
      have hdB : (DeltaRing.delta p B_n).vars ⊆ Finset.range (n + 2) :=
        vars_delta_subset (p := p) hB_vars
      refine vars_sub_subset_finset ?_ ?_
      · exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_pow _ _).trans (by simp)) hdB)
      · exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hq₀_sub)
    have hA_next_vars : A_next.vars ⊆ Finset.range (n + 2) := by
      have hdB : (DeltaRing.delta p B_n).vars ⊆ Finset.range (n + 2) :=
        vars_delta_subset (p := p) hB_vars
      have hdA : (DeltaRing.delta p A_n).vars ⊆ Finset.range (n + 2) :=
        vars_delta_subset (p := p) hA_vars
      have hAp : (A_n ^ p).vars ⊆ Finset.range (n + 2) :=
        (MvPolynomial.vars_pow _ _).trans (hA_vars.trans (Finset.range_mono (Nat.le_succ (n + 1))))
      have hdp_v : (DeltaRing.delta p (p : MvPolynomial ℕ W)).vars ⊆ Finset.range (n + 2) := by
        rw [DeltaRing.delta_natCast_p]
        exact vars_sub_subset_finset (by simp)
          ((MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _))
      have hp_v : ((p : MvPolynomial ℕ W) ^ (p - 1)).vars ⊆ Finset.range (n + 2) :=
        (MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _)
      have hp2_v : ((p : MvPolynomial ℕ W) ^ (p - 2)).vars ⊆ Finset.range (n + 2) :=
        (MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _)
      refine vars_sub_subset_finset ?_
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hq₀_sub))
      refine vars_sub_subset_finset ?_
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset hp2_v hAp))
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hp_v hdp_v)) hdA)))
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hdB)))
      refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ hD_vars)
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
        ((MvPolynomial.vars_pow _ _).trans (by simp))
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          (vars_natCast_subset _ _) (by simp))))
    refine ⟨C_next, B_next, A_next, hC_next_vars, hB_next_vars, hA_next_vars, ?_⟩
    have hEn' : prismEq (p := p) ξ gLift n = MvPolynomial.C φξ * MvPolynomial.X (n + 1) + R_n := by
      dsimp only [φξ, v_n, R_n]; rw [hEn]; ring
    have hR_eq : R_n = T₁ + T₂ + T₃ + T₄ := rfl
    have hpow_ξ : (MvPolynomial.C ξ : MvPolynomial ℕ W) ^ p =
        MvPolynomial.C ξ * MvPolynomial.C ξ ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    have hpow_p1 : (p : MvPolynomial ℕ W) ^ p =
        (p : MvPolynomial ℕ W) * (p : MvPolynomial ℕ W) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    have hpow_p2 : (p : MvPolynomial ℕ W) ^ (p - 1) =
        (p : MvPolynomial ℕ W) * (p : MvPolynomial ℕ W) ^ (p - 2) := by
      have h2 := hp.two_le
      rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
    have hφξ_step : (DeltaRing.frobeniusLift p)^[n + 2] ξ =
        φξ ^ p + (p : W) * DeltaRing.delta p φξ := by
      rw [Function.iterate_succ_apply', DeltaRing.frobeniusLift_apply]
    have hδφξ : DeltaRing.delta p φξ =
        (DeltaRing.frobeniusLift p)^[n + 1] (DeltaRing.delta p ξ) :=
      iterate_frobeniusLift_delta (p := p) ξ (n + 1)
    rw [prismEq_succ, hEn', DeltaRing.delta_add, DeltaRing.delta_mul, mvPolyDelta_C, mvPolyDelta_X,
      hq₀_eq, hR_eq, DeltaRing.delta_add, DeltaRing.delta_add, DeltaRing.delta_add]
    dsimp only [T₁, T₂, T₃, T₄]
    rw [DeltaRing.delta_mul, mvPolyDelta_C, hD_eq,
      DeltaRing.delta_mul, mvPolyDelta_C,
      DeltaRing.delta_mul, DeltaRing.delta_natCast_p,
      hφξ_step, hδφξ]
    conv_lhs => arg 2; rw [hφξ_span']
    simp only [map_add, map_pow, map_mul, map_natCast]
    dsimp only [C_next, B_next, A_next, T₁, T₂, T₃, T₄]
    rw [DeltaRing.delta_natCast_p]
    linear_combination hpow_ξ * DeltaRing.delta p B_n + hpow_p1 * DeltaRing.delta p A_n -
      hpow_p2 * A_n ^ p

lemma coeff_zero_iterate_frobenius {S₀ : Type u} [CommRing S₀] [CharP S₀ p] (w : WittVector p S₀) :
    ∀ n : ℕ, ((DeltaRing.frobeniusLift p)^[n] w).coeff 0 = (w.coeff 0) ^ (p ^ n)
  | 0 => by simp
  | n + 1 => by
    have hstep : ((DeltaRing.frobeniusLift p)^[n + 1] w).coeff 0 =
        (((DeltaRing.frobeniusLift p)^[n] w).coeff 0) ^ p := by
      rw [Function.iterate_succ_apply']
      have hf : DeltaRing.frobeniusLift p ((DeltaRing.frobeniusLift p)^[n] w) =
          WittVector.frobenius ((DeltaRing.frobeniusLift p)^[n] w) :=
        RingHom.congr_fun (WittVector.frobeniusLift_eq_frobenius (p := p) (R := S₀)) _
      rw [hf, WittVector.coeff_frobenius_charP]
    rw [hstep, coeff_zero_iterate_frobenius w n, pow_succ, pow_mul]

/-- Mod-`p` image of `prismEq ξ gLift n` in `MvPolynomial ℕ S₀`. -/
noncomputable def prismEqModP {S₀ : Type u} [CommRing S₀] (ξ gLift : WittVector p S₀) (n : ℕ) :
    MvPolynomial ℕ S₀ :=
  MvPolynomial.map (WittVector.constantCoeff (p := p) (R := S₀)) (prismEq (p := p) ξ gLift n)

lemma prismEqModP_decomp {S₀ : Type u} [CommRing S₀] [CharP S₀ p]
    (ξ gLift : WittVector p S₀) (n : ℕ) :
    ∃ Cm_n Bm_n : MvPolynomial ℕ S₀,
      Cm_n.vars ⊆ Finset.range n ∧
      Bm_n.vars ⊆ Finset.range (n + 1) ∧
      prismEqModP (p := p) ξ gLift n =
        MvPolynomial.C ((ξ.coeff 0) ^ (p ^ (n + 1))) * MvPolynomial.X (n + 1) +
        MvPolynomial.C ((ξ.coeff 1) ^ (p ^ n)) * MvPolynomial.X n ^ p +
        Cm_n + MvPolynomial.C (ξ.coeff 0) * Bm_n := by
  obtain ⟨C_n, B_n, A_n, hC, hB, _, hEq⟩ := prismEq_decomp (p := p) ξ gLift n
  let red : MvPolynomial ℕ (WittVector p S₀) →+* MvPolynomial ℕ S₀ :=
    MvPolynomial.map (WittVector.constantCoeff (p := p) (R := S₀))
  refine ⟨red C_n, red B_n, (MvPolynomial.vars_map _ _).trans hC,
    (MvPolynomial.vars_map _ _).trans hB, ?_⟩
  have hp0 : (p : MvPolynomial ℕ S₀) = 0 := by
    rw [← map_natCast MvPolynomial.C, CharP.cast_eq_zero S₀ p, map_zero]
  rw [prismEqModP, hEq]
  simp only [map_add, map_mul, map_pow, map_natCast, MvPolynomial.map_C, MvPolynomial.map_X,
    WittVector.constantCoeff_apply, coeff_zero_iterate_frobenius, WittVector.delta_coeff_zero,
    hp0, zero_mul, add_zero]
  rfl

end PrismEquations


end DirectSummand

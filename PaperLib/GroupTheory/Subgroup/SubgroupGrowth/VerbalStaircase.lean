module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.DiscretePoly
public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.NilpotentPolynomial
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.MalcevPolycyclic
public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.RationalFitting

import Mathlib.Data.Nat.Choose.Sum

/-!
# Verbal Width Helpers, Marginal Subgroups, and the Polynomial-to-Staircase Lemma

This module provides the foundational verbal-width combinatorics, word-shift expansions, marginal
subgroup properties, discrete polynomial / window-product difference calculus, and the
polynomial-to-staircase contradiction lemma (`PaperLib.staircase_contradiction`) used in the proof
of the Segal–Stroud verbal ellipticity theorem for virtually polycyclic groups (Stroud 1966;
Segal 2009, Ch. 4).

## Main declarations

* `PaperLib.InWidth`, `PaperLib.HasFinWidth`, `PaperLib.IsMarginal`: bounded verbal width, finite
  verbal width, and marginality with respect to a word `w : FreeGroup (Fin n)`.
* `PaperLib.hasFinWidth_of_quotient_and_bounded_normal`,
  `PaperLib.bounded_width_of_finite_subgroup`: extension of finite verbal width across normal
  subgroups of bounded width.
* `PaperLib.evalWord_shift_wordProd`: shifting one coordinate of a word evaluation by `z ^ m`
  (`z ∈ N ◁ G`) produces a product of `m`-th powers of elements of `N`.
* `PaperLib.verbalSubgroup_le_of_sup_marginal`: if `D ⊔ N = ⊤` with `N ◁ G` marginal for `w`, then
  `w(G) ≤ w(D)`.
* `PaperLib.staircase_contradiction`: in a minimal counterexample `G` with torsion-free f.g.
  nilpotent `F ◁ G`, no bounded-width polynomial curve `f : ℤ → F` with `f 0 = 1`, `f 1 ≠ 1` can
  exist.

## References

* D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series 361,
  Cambridge Univ. Press, 2009, Ch. 1 & Ch. 4.
* P. W. Stroud, *Topics in the Theory of Verbal Subgroups*, Ph.D. thesis, Cambridge Univ., 1966.
-/

public section

open scoped commutatorElement

namespace PaperLib

section WidthHelpers

/-- `InWidth G w M x` means `x` is a product of at most `M` values of `w` and their inverses. -/
@[expose] def InWidth (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) (M : ℕ)
    (x : G) : Prop :=
  ∃ L : List ((Fin n → G) × Bool), L.length ≤ M ∧
    (L.map fun p ↦ if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod = x

/-- `HasFinWidth G w` means `w` has finite verbal width in `G`. -/
@[expose] def HasFinWidth (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) : Prop :=
  ∃ N : ℕ, ∀ x ∈ Group.verbalSubgroup G {w}, InWidth G w N x

@[simp] theorem inWidth_one {G : Type*} [Group G] {n : ℕ} (w : FreeGroup (Fin n)) :
    InWidth G w 0 1 :=
  ⟨[], le_rfl, by simp⟩

theorem inWidth_mono {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {M₁ M₂ : ℕ}
    {x : G} (h : InWidth G w M₁ x) (hle : M₁ ≤ M₂) : InWidth G w M₂ x := by
  obtain ⟨L, hlen, hprod⟩ := h
  exact ⟨L, hlen.trans hle, hprod⟩

theorem inWidth_evalWord {G : Type*} [Group G] {n : ℕ} (w : FreeGroup (Fin n))
    (g : Fin n → G) : InWidth G w 1 (FreeGroup.evalWord w g) :=
  ⟨[(g, true)], le_rfl, by simp⟩

theorem inWidth_mul {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {M₁ M₂ : ℕ}
    {x y : G} (hx : InWidth G w M₁ x) (hy : InWidth G w M₂ y) :
    InWidth G w (M₁ + M₂) (x * y) := by
  obtain ⟨L₁, hL₁, hp₁⟩ := hx
  obtain ⟨L₂, hL₂, hp₂⟩ := hy
  refine ⟨L₁ ++ L₂, by simp; omega, ?_⟩
  simp [hp₁, hp₂]

theorem inWidth_inv {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {M : ℕ} {x : G}
    (hx : InWidth G w M x) : InWidth G w M x⁻¹ := by
  obtain ⟨L, hlen, rfl⟩ := hx
  refine ⟨(L.reverse).map fun p ↦ (p.1, !p.2), by simp [hlen], ?_⟩
  clear hlen
  induction L with
  | nil => simp
  | cons p t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
    rw [ih]
    cases p.2 <;> simp

theorem inWidth_conj {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {M : ℕ} {x : G}
    (hx : InWidth G w M x) (g : G) : InWidth G w M (g * x * g⁻¹) := by
  obtain ⟨L, hlen, rfl⟩ := hx
  refine ⟨L.map fun p ↦ (fun i ↦ g * p.1 i * g⁻¹, p.2), by simp [hlen], ?_⟩
  have hhom : ∀ p : (Fin n → G) × Bool,
      (if p.2 then FreeGroup.evalWord w (fun i ↦ g * p.1 i * g⁻¹)
        else (FreeGroup.evalWord w (fun i ↦ g * p.1 i * g⁻¹))⁻¹) =
      MulAut.conj g
        (if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹) := by
    rintro ⟨f, b⟩
    have hev : FreeGroup.evalWord w (fun i ↦ g * f i * g⁻¹) =
        MulAut.conj g (FreeGroup.evalWord w f) := by
      simpa [Function.comp_def, MulAut.conj_apply] using
        (FreeGroup.map_evalWord (MulAut.conj g).toMonoidHom w f).symm
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hev, map_inv]
    · simp only [↓reduceIte, hev]
  calc (List.map (fun p ↦ if p.2 then FreeGroup.evalWord w p.1
          else (FreeGroup.evalWord w p.1)⁻¹)
          (L.map fun p ↦ (fun i ↦ g * p.1 i * g⁻¹, p.2))).prod
      = (L.map fun p ↦ MulAut.conj g
          (if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹)).prod := by
        simp [List.map_map, Function.comp_def, hhom]
    _ = MulAut.conj g (L.map fun p ↦
          if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod := by
        simpa [List.map_map, Function.comp_def] using
          (map_list_prod (MulAut.conj g).toMonoidHom (L.map fun p ↦
            if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹)).symm
    _ = g * (L.map fun p ↦
          if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod * g⁻¹ :=
        rfl

theorem inWidth_comm {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {M : ℕ} {x : G}
    (hx : InWidth G w M x) (g : G) : InWidth G w (M + M) ⁅x, g⁆ := by
  have h1 : ⁅x, g⁆ = x * (g * x⁻¹ * g⁻¹) := by rw [commutatorElement_def]; group
  rw [h1]
  exact inWidth_mul hx (inWidth_conj (inWidth_inv hx) g)

theorem inWidth_groupDelta {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {M : ℕ}
    {f : ℤ → G} (hf : ∀ m : ℤ, InWidth G w M (f m)) (m : ℤ) :
    InWidth G w (M + M) (groupDelta f m) :=
  inWidth_mul (hf (m + 1)) (inWidth_inv (hf m))

theorem inWidth_groupDelta_iterate {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)}
    {M : ℕ} {f : ℤ → G} (hf : ∀ m : ℤ, InWidth G w M (f m)) (t : ℕ) (m : ℤ) :
    InWidth G w (M * 2 ^ t) ((groupDelta^[t] f) m) := by
  induction t generalizing m with
  | zero => simpa using hf m
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h := inWidth_groupDelta ih m
    have hmul : M * 2 ^ t + M * 2 ^ t = M * 2 ^ (t + 1) := by ring
    exact hmul ▸ h

theorem inWidth_mem_verbalSubgroup {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)}
    {M : ℕ} {x : G} (hx : InWidth G w M x) : x ∈ Group.verbalSubgroup G {w} := by
  obtain ⟨L, _, rfl⟩ := hx
  refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
  have hev : FreeGroup.evalWord w p.1 ∈ Group.verbalSubgroup G {w} :=
    Group.evalWord_mem_verbalSubgroup (Set.mem_singleton w) p.1
  cases p.2
  · exact (Group.verbalSubgroup G {w}).inv_mem hev
  · exact hev

theorem inWidth_map {G H : Type*} [Group G] [Group H] {n : ℕ} {w : FreeGroup (Fin n)}
    {M : ℕ} (φ : G →* H) {x : G} (hx : InWidth G w M x) : InWidth H w M (φ x) := by
  obtain ⟨L, hlen, rfl⟩ := hx
  refine ⟨L.map fun p ↦ (φ ∘ p.1, p.2), by simp [hlen], ?_⟩
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  rcases p with ⟨g, b⟩
  cases b <;> simp [FreeGroup.map_evalWord]

theorem isVirtuallyPolycyclic_of_surjective {G H : Type*} [Group G] [Group H]
    [Group.IsVirtuallyPolycyclic G] (φ : G →* H) (hφ : Function.Surjective φ) :
    Group.IsVirtuallyPolycyclic H := by
  obtain ⟨K, hKfi, hKpoly⟩ :=
    Group.IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  have : K.FiniteIndex := hKfi
  have : Group.IsPolycyclic K := hKpoly
  have hfi : (K.map φ).FiniteIndex := by
    have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    let ψ : G ⧸ K → H ⧸ K.map φ :=
      Quotient.map' φ fun a b h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        refine ⟨a⁻¹ * b, h, ?_⟩
        simp [map_mul, map_inv]
    have hψ : Function.Surjective ψ := fun q ↦ by
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨g, rfl⟩ := hφ h
      exact ⟨QuotientGroup.mk g, rfl⟩
    have : Finite (H ⧸ K.map φ) := Finite.of_surjective ψ hψ
    exact Subgroup.finiteIndex_of_finite_quotient
  have hpoly : Group.IsPolycyclic (K.map φ) :=
    Group.IsPolycyclic.of_surjective (φ.subgroupMap K) (φ.subgroupMap_surjective K)
  exact Group.isVirtuallyPolycyclic_iff.mpr ⟨K.map φ, hfi, hpoly⟩

theorem hasFinWidth_of_quotient_and_bounded_normal {G : Type*} [Group G] {n : ℕ}
    {w : FreeGroup (Fin n)} (K : Subgroup G) [K.Normal]
    (hQ : HasFinWidth (G ⧸ K) w)
    (hK : ∃ M : ℕ, ∀ x ∈ K ⊓ Group.verbalSubgroup G {w}, InWidth G w M x) :
    HasFinWidth G w := by
  obtain ⟨N₁, hN₁⟩ := hQ
  obtain ⟨M, hM⟩ := hK
  refine ⟨N₁ + M, fun x hx ↦ ?_⟩
  let π := QuotientGroup.mk' K
  have hπx : π x ∈ Group.verbalSubgroup (G ⧸ K) {w} := by
    rw [← Group.map_verbalSubgroup_of_surjective π (QuotientGroup.mk'_surjective K)]
    exact ⟨x, hx, rfl⟩
  obtain ⟨L, hLlen, hLprod⟩ := hN₁ (π x) hπx
  choose lift hlift using QuotientGroup.mk'_surjective K
  let L' : List ((Fin n → G) × Bool) := L.map fun p ↦ (fun i ↦ lift (p.1 i), p.2)
  let y : G := (L'.map fun p ↦
    if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod
  have hy_w : InWidth G w N₁ y := ⟨L', by simp [L', hLlen], rfl⟩
  have hπy : π y = π x := by
    rw [← hLprod]
    simp only [y, L', map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    rcases p with ⟨g, b⟩
    have hcomp : π ∘ (fun i ↦ lift (g i)) = g := funext fun i ↦ hlift (g i)
    cases b <;> simp [FreeGroup.map_evalWord, hcomp]
  have hdiffK : y⁻¹ * x ∈ K := QuotientGroup.eq.mp hπy
  have hdiffW : y⁻¹ * x ∈ Group.verbalSubgroup G {w} :=
    (Group.verbalSubgroup G {w}).mul_mem
      ((Group.verbalSubgroup G {w}).inv_mem (inWidth_mem_verbalSubgroup hy_w)) hx
  have hdiff_w : InWidth G w M (y⁻¹ * x) := hM (y⁻¹ * x) ⟨hdiffK, hdiffW⟩
  have hxeq : x = y * (y⁻¹ * x) := by group
  rw [hxeq]
  exact inWidth_mul hy_w hdiff_w

theorem bounded_width_of_finite_subgroup {G : Type*} [Group G] {n : ℕ}
    {w : FreeGroup (Fin n)} (K : Subgroup G) [Finite K]
    (hKW : K ≤ Group.verbalSubgroup G {w}) :
    ∃ M : ℕ, ∀ x ∈ K, InWidth G w M x := by
  classical
  have hex : ∀ x ∈ Group.verbalSubgroup G {w}, ∃ M : ℕ, InWidth G w M x := by
    intro x hx
    rw [Group.verbalSubgroup_eq_closure] at hx
    refine Subgroup.closure_induction
      (p := fun y _ ↦ ∃ M : ℕ, InWidth G w M y) ?_ ?_ ?_ ?_ hx
    · rintro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨u, hu, g, rfl⟩
      rw [Set.mem_singleton_iff.mp hu]
      exact ⟨1, inWidth_evalWord w g⟩
    · exact ⟨0, inWidth_one w⟩
    · rintro y z _ _ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
      exact ⟨M₁ + M₂, inWidth_mul h₁ h₂⟩
    · rintro y _ ⟨M, h⟩
      exact ⟨M, inWidth_inv h⟩
  have : Fintype K := Fintype.ofFinite K
  choose M hM using fun x : K ↦ hex x.val (hKW x.property)
  refine ⟨Finset.univ.sup M, fun x hx ↦ ?_⟩
  exact inWidth_mono (hM ⟨x, hx⟩) (Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : K)))

theorem map_groupDelta_iterate {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (f : ℤ → G) (t : ℕ) :
    (fun z ↦ φ ((groupDelta^[t] f) z)) = groupDelta^[t] (fun z ↦ φ (f z)) :=
  funext fun z ↦ map_groupDelta φ f t z

end WidthHelpers

section WordShiftAndMarginal

private def evalList {G : Type*} [Group G] {n : ℕ} (u : List (Fin n × Bool))
    (g : Fin n → G) : G :=
  (u.map fun p ↦ cond p.2 (g p.1) (g p.1)⁻¹).prod

private lemma evalWord_eq_evalList {G : Type*} [Group G] {n : ℕ} (w : FreeGroup (Fin n))
    (g : Fin n → G) : FreeGroup.evalWord w g = evalList (FreeGroup.toWord w) g := by
  conv_lhs => rw [FreeGroup.evalWord_def, ← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  rfl

private lemma evalList_shift_wordProd {G : Type*} [Group G] {n : ℕ} (N : Subgroup G) [N.Normal]
    (u : List (Fin n × Bool)) {z : G} (hz : z ∈ N) (g : Fin n → G) (i : Fin n) :
    ∃ y : Fin u.length → N, ∀ m : ℤ,
      evalList u (Function.update g i (z ^ m * g i)) * (evalList u g)⁻¹ =
        (List.ofFn fun j ↦ (y j).val ^ m).prod := by
  induction u with
  | nil =>
    exact ⟨Fin.elim0, fun _ ↦ by simp [evalList]⟩
  | cons p t ih =>
    obtain ⟨yt, hyt⟩ := ih
    rcases p with ⟨a, b⟩
    let A₀ : G := cond b (g a) (g a)⁻¹
    have hconj : ∀ m : ℤ,
        A₀ * (List.ofFn fun j : Fin t.length ↦ (yt j).val ^ m).prod * A₀⁻¹ =
          (List.ofFn fun j : Fin t.length ↦ (A₀ * (yt j).val * A₀⁻¹) ^ m).prod := fun m ↦ by
      have h1 := map_list_prod (MulAut.conj A₀).toMonoidHom
        (List.ofFn fun j : Fin t.length ↦ (yt j).val ^ m)
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, List.map_ofFn,
        Function.comp_def, map_zpow] using h1
    by_cases hai : a = i
    · subst hai
      cases b with
      | false =>
        let y₀ : N := ⟨A₀ * z⁻¹ * A₀⁻¹, ‹N.Normal›.conj_mem _ (N.inv_mem hz) A₀⟩
        let y : Fin (t.length + 1) → N :=
          Fin.cons y₀ fun j ↦ ⟨A₀ * (yt j).val * A₀⁻¹, ‹N.Normal›.conj_mem _ (yt j).property A₀⟩
        refine ⟨y, fun m ↦ ?_⟩
        rw [List.ofFn_succ]
        simp only [y, Fin.cons_zero, Fin.cons_succ, List.prod_cons, ← hconj m, ← hyt m]
        have hstep : (z ^ m * g a)⁻¹ = y₀.val ^ m * A₀ := by
          have hy₀ : y₀.val ^ m = A₀ * (z⁻¹) ^ m * A₀⁻¹ := by
            have h := (map_zpow (MulAut.conj A₀).toMonoidHom z⁻¹ m).symm
            simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h
          rw [hy₀, mul_inv_rev, inv_zpow]
          simp only [A₀, Bool.cond_false]
          group
        simp only [evalList, List.map_cons, List.prod_cons, Function.update_self, Bool.cond_false]
        rw [hstep]
        simp only [A₀, Bool.cond_false]
        group
      | true =>
        let y₀ : N := ⟨z, hz⟩
        let y : Fin (t.length + 1) → N :=
          Fin.cons y₀ fun j ↦ ⟨A₀ * (yt j).val * A₀⁻¹, ‹N.Normal›.conj_mem _ (yt j).property A₀⟩
        refine ⟨y, fun m ↦ ?_⟩
        rw [List.ofFn_succ]
        simp only [y, y₀, Fin.cons_zero, Fin.cons_succ, List.prod_cons, ← hconj m, ← hyt m]
        simp only [evalList, List.map_cons, List.prod_cons, Function.update_self, Bool.cond_true,
          A₀]
        group
    · let y : Fin (t.length + 1) → N :=
        Fin.cons 1 fun j ↦ ⟨A₀ * (yt j).val * A₀⁻¹, ‹N.Normal›.conj_mem _ (yt j).property A₀⟩
      refine ⟨y, fun m ↦ ?_⟩
      rw [List.ofFn_succ]
      simp only [y, Fin.cons_zero, Fin.cons_succ, List.prod_cons, Subgroup.coe_one, one_zpow,
        one_mul, ← hconj m, ← hyt m, evalList, List.map_cons, List.prod_cons,
        Function.update_of_ne hai]
      change A₀ * _ * (A₀ * _)⁻¹ = A₀ * (_ * _) * A₀⁻¹
      group

theorem evalWord_shift_wordProd {G : Type*} [Group G] {n : ℕ} (N : Subgroup G) [N.Normal]
    (w : FreeGroup (Fin n)) {z : G} (hz : z ∈ N) (g : Fin n → G) (i : Fin n) :
    ∃ y : Fin (FreeGroup.toWord w).length → N, ∀ m : ℤ,
      FreeGroup.evalWord w (Function.update g i (z ^ m * g i)) * (FreeGroup.evalWord w g)⁻¹ =
        (List.ofFn fun j ↦ (y j).val ^ m).prod := by
  simpa only [evalWord_eq_evalList] using evalList_shift_wordProd N (FreeGroup.toWord w) hz g i

/-- An element `z : G` is marginal for `w : FreeGroup (Fin n)` if multiplying any input coordinate
on the left by `z` leaves `FreeGroup.evalWord w` unchanged. -/
@[expose] def IsMarginal (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) (z : G) : Prop :=
  ∀ (g : Fin n → G) (i : Fin n),
    FreeGroup.evalWord w (Function.update g i (z * g i)) = FreeGroup.evalWord w g

theorem evalWord_eq_of_marginal_mul_right {G : Type*} [Group G] {n : ℕ}
    {w : FreeGroup (Fin n)} {N : Subgroup G} [N.Normal]
    (hN : ∀ z ∈ N, IsMarginal G w z) (d f : Fin n → G) (hf : ∀ i, f i ∈ N) :
    FreeGroup.evalWord w (fun i ↦ d i * f i) = FreeGroup.evalWord w d := by
  classical
  have hstep : ∀ s : Finset (Fin n),
      FreeGroup.evalWord w (fun i ↦ if i ∈ s then d i * f i else d i) =
        FreeGroup.evalWord w d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hupd : (fun i ↦ if i ∈ insert a s then d i * f i else d i) =
          Function.update (fun i ↦ if i ∈ s then d i * f i else d i) a
            ((d a * f a * (d a)⁻¹) * (if a ∈ s then d a * f a else d a)) := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
      rw [hupd, hN _ (‹N.Normal›.conj_mem (f a) (hf a) (d a)), ih]
  simpa using hstep Finset.univ

theorem verbalSubgroup_le_of_sup_marginal {G : Type*} [Group G] {n : ℕ}
    {w : FreeGroup (Fin n)} {D N : Subgroup G} [N.Normal]
    (hsup : D ⊔ N = ⊤) (hN : ∀ z ∈ N, IsMarginal G w z) :
    Group.verbalSubgroup G {w} ≤ (Group.verbalSubgroup D {w}).map D.subtype := by
  rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
  rintro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, g, rfl⟩
  rw [Set.mem_singleton_iff.mp hu]
  have hfac : ∀ i : Fin n, ∃ d : D, ∃ f ∈ N, d.val * f = g i := fun i ↦ by
    have hgi : g i ∈ D ⊔ N := hsup.symm ▸ Subgroup.mem_top _
    have hle : D ⊔ N ≤
        { carrier := {t : G | ∃ d ∈ D, ∃ f ∈ N, d * f = t}
          one_mem' := ⟨1, D.one_mem, 1, N.one_mem, mul_one 1⟩
          mul_mem' := by
            rintro _ _ ⟨d₁, hd₁, f₁, hf₁, rfl⟩ ⟨d₂, hd₂, f₂, hf₂, rfl⟩
            refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, (d₂⁻¹ * f₁ * d₂) * f₂,
              N.mul_mem (by simpa using ‹N.Normal›.conj_mem f₁ hf₁ d₂⁻¹) hf₂, ?_⟩
            group
          inv_mem' := by
            rintro _ ⟨d, hd, f, hf, rfl⟩
            exact ⟨d⁻¹, D.inv_mem hd, d * f⁻¹ * d⁻¹,
              ‹N.Normal›.conj_mem f⁻¹ (N.inv_mem hf) d, by group⟩ } := by
      refine sup_le ?_ ?_
      · intro d hd; exact ⟨d, hd, 1, N.one_mem, mul_one d⟩
      · intro f hf; exact ⟨1, D.one_mem, f, hf, one_mul f⟩
    obtain ⟨d, hd, f, hf, hEq⟩ := hle hgi
    exact ⟨⟨d, hd⟩, f, hf, hEq⟩
  choose d f hf hdf using hfac
  have hg : g = fun i ↦ (d i).val * f i := funext fun i ↦ (hdf i).symm
  rw [hg, evalWord_eq_of_marginal_mul_right hN (fun i ↦ (d i).val) f hf]
  refine ⟨FreeGroup.evalWord w d,
    Group.evalWord_mem_verbalSubgroup (Set.mem_singleton w) d, ?_⟩
  simpa [Function.comp_def] using FreeGroup.map_evalWord D.subtype w d

theorem isMarginal_map {G H : Type*} [Group G] [Group H] {n : ℕ} {w : FreeGroup (Fin n)}
    (φ : G →* H) (hφ : Function.Surjective φ) {z : G} (hz : IsMarginal G w z) :
    IsMarginal H w (φ z) := by
  intro g i
  choose g₀ hg₀ using fun j ↦ hφ (g j)
  have h1 := congrArg φ (hz g₀ i)
  rw [FreeGroup.map_evalWord, FreeGroup.map_evalWord] at h1
  have hcomp1 : φ ∘ g₀ = g := funext hg₀
  have hcomp2 : φ ∘ Function.update g₀ i (z * g₀ i) = Function.update g i (φ z * g i) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [hg₀ j]
    · simp [hji, hg₀ j]
  rwa [hcomp1, hcomp2] at h1

end WordShiftAndMarginal

section AbelianScalingAndStaircase

private lemma intDelta_iterate_add (t : ℕ) (P Q : ℤ → ℤ) :
    (intDelta^[t] fun z ↦ P z + Q z) = fun z ↦ (intDelta^[t] P) z + (intDelta^[t] Q) z := by
  induction t generalizing P Q with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : intDelta (fun z ↦ P z + Q z) = fun z ↦ intDelta P z + intDelta Q z := by
      funext z; simp only [intDelta_apply]; ring
    rw [hstep]
    exact ih (intDelta P) (intDelta Q)

private lemma intDelta_iterate_const_mul (t : ℕ) (c : ℤ) (P : ℤ → ℤ) :
    (intDelta^[t] fun z ↦ c * P z) = fun z ↦ c * (intDelta^[t] P) z := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : intDelta (fun z ↦ c * P z) = fun z ↦ c * intDelta P z := by
      funext z; simp only [intDelta_apply]; ring
    rw [hstep]
    exact ih (intDelta P)

private lemma intDelta_iterate_zero (t : ℕ) :
    (intDelta^[t] fun _ : ℤ ↦ (0 : ℤ)) = fun _ ↦ 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext z; simp [intDelta_apply]

private lemma intDelta_iterate_finset_sum {ι : Type*} (s : Finset ι) (t : ℕ)
    (F : ι → ℤ → ℤ) :
    (intDelta^[t] fun z ↦ ∑ i ∈ s, F i z) = fun z ↦ ∑ i ∈ s, (intDelta^[t] (F i)) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intDelta_iterate_zero t
  | insert a s ha ih =>
    have h1 : (fun z ↦ ∑ i ∈ insert a s, F i z) =
        fun z ↦ F a z + ∑ i ∈ s, F i z := funext fun z ↦ Finset.sum_insert ha
    rw [h1, intDelta_iterate_add, ih]
    funext z
    exact (Finset.sum_insert (f := fun i ↦ (intDelta^[t] (F i)) z) ha).symm

private lemma isMvRatPolyDeg_pow (j : ℕ) :
    IsMvRatPolyDeg j (fun a : Fin 1 → ℤ ↦ (a 0) ^ j) := by
  induction j with
  | zero => simpa using isMvRatPolyDeg_const (m := 1) 1
  | succ j ih =>
    simpa [pow_succ] using ih.mul (isMvRatPolyDeg_coord (m := 1) 0)

private lemma intDelta_iterate_pow_lt {j d : ℕ} (hjd : j < d) :
    (intDelta^[d] fun k : ℤ ↦ k ^ j) = fun _ ↦ 0 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjd)
  rw [hr, add_comm, Function.iterate_add_apply]
  have h0 : (intDelta^[j + 1] fun k : ℤ ↦ k ^ j) = fun _ ↦ 0 :=
    intDelta_iterate_eq_zero_of_isMvRatPolyDeg (isMvRatPolyDeg_pow j)
  rw [h0]
  exact intDelta_iterate_zero r

private lemma intDelta_iterate_pow_self (d : ℕ) :
    (intDelta^[d] fun k : ℤ ↦ k ^ d) = fun _ ↦ (d.factorial : ℤ) := by
  induction d with
  | zero => funext z; simp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    have hstep : intDelta (fun k : ℤ ↦ k ^ (d + 1)) =
        fun k ↦ ((d + 1 : ℕ) : ℤ) * k ^ d +
          ∑ j ∈ Finset.range d, ((d + 1).choose j : ℤ) * k ^ j := by
      funext k
      rw [intDelta_apply, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
        one_pow, mul_one, mul_one, add_sub_cancel_right, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_succ_self_right]
      rw [add_comm]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hstep, intDelta_iterate_add, intDelta_iterate_const_mul, ih, intDelta_iterate_finset_sum]
    funext z
    dsimp only
    have hsum0 : ∑ j ∈ Finset.range d,
        (intDelta^[d] fun k : ℤ ↦ ((d + 1).choose j : ℤ) * k ^ j) z = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [intDelta_iterate_const_mul, intDelta_iterate_pow_lt (Finset.mem_range.mp hj)]
      simp
    rw [hsum0, add_zero, Nat.factorial_succ]
    push_cast
    ring

private def winProd {B : Type*} [CommGroup B] (k : ℕ) (ψ : ℤ → B) : ℤ → B :=
  fun m ↦ ∏ r ∈ Finset.range k, ψ (m + (r : ℤ))

private lemma groupDelta_winProd {B : Type*} [CommGroup B] (k : ℕ) (ψ : ℤ → B) :
    groupDelta (winProd k ψ) = winProd k (groupDelta ψ) := by
  funext m
  simp only [groupDelta_apply, winProd, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [show m + 1 + (r : ℤ) = (m + (r : ℤ)) + 1 by ring]

private lemma groupDelta_scale_nat {B : Type*} [CommGroup B] (k : ℕ) (ψ : ℤ → B) :
    groupDelta (fun m ↦ ψ ((k : ℤ) * m)) =
      fun m ↦ winProd k (groupDelta ψ) ((k : ℤ) * m) := by
  funext m
  simp only [groupDelta_apply, winProd]
  have htel : ∀ t : ℕ, ∏ r ∈ Finset.range t, (ψ ((k : ℤ) * m + (r : ℤ) + 1) *
      (ψ ((k : ℤ) * m + (r : ℤ)))⁻¹) =
      ψ ((k : ℤ) * m + (t : ℤ)) * (ψ ((k : ℤ) * m))⁻¹ := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Finset.prod_range_succ, iht]
      push_cast
      rw [show (k : ℤ) * m + ((t : ℤ) + 1) = (k : ℤ) * m + (t : ℤ) + 1 by ring]
      calc (ψ ((k : ℤ) * m + (t : ℤ)) * (ψ ((k : ℤ) * m))⁻¹) *
            (ψ ((k : ℤ) * m + (t : ℤ) + 1) * (ψ ((k : ℤ) * m + (t : ℤ)))⁻¹)
          = (ψ ((k : ℤ) * m + (t : ℤ) + 1) * (ψ ((k : ℤ) * m))⁻¹) *
              (ψ ((k : ℤ) * m + (t : ℤ)) * (ψ ((k : ℤ) * m + (t : ℤ)))⁻¹) := by ac_rfl
        _ = ψ ((k : ℤ) * m + (t : ℤ) + 1) * (ψ ((k : ℤ) * m))⁻¹ := by simp
  rw [htel k, show (k : ℤ) * (m + 1) = (k : ℤ) * m + (k : ℤ) by ring]

private lemma groupDelta_iterate_scale_nat {B : Type*} [CommGroup B] (k d : ℕ) (ψ : ℤ → B) :
    (groupDelta^[d] fun m ↦ ψ ((k : ℤ) * m)) =
      fun m ↦ ((winProd k)^[d] (groupDelta^[d] ψ)) ((k : ℤ) * m) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hcomm : ∀ t : ℕ, ∀ φ : ℤ → B,
        groupDelta ((winProd k)^[t] φ) = (winProd k)^[t] (groupDelta φ) := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro φ
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', groupDelta_winProd, iht]
    rw [Function.iterate_succ_apply', ih, groupDelta_scale_nat, hcomm d]
    funext m
    rw [← Function.iterate_succ_apply' (winProd k), ← Function.iterate_succ_apply' groupDelta]

private lemma winProd_iterate_const {B : Type*} [CommGroup B] (k d : ℕ) (c : B) :
    ((winProd k)^[d] fun _ : ℤ ↦ c) = fun _ ↦ c ^ (k ^ d) := by
  induction d with
  | zero => funext _; simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    funext m
    simp only [winProd, Finset.prod_const, Finset.card_range, ← pow_mul, pow_succ]

private lemma groupDelta_iterate_eq_of_eq_on_nonneg {B : Type*} [Group B] (t : ℕ)
    {f g : ℤ → B} (hfg : ∀ m : ℤ, 0 ≤ m → f m = g m) :
    ∀ m : ℤ, 0 ≤ m → (groupDelta^[t] f) m = (groupDelta^[t] g) m := by
  induction t with
  | zero => exact hfg
  | succ t ih =>
    intro m hm
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [groupDelta_apply, ih (m + 1) (by omega), ih m hm]

private lemma groupDelta_iterate_zpow_const {B : Type*} [CommGroup B] (c : B) (P : ℤ → ℤ)
    (t : ℕ) (m : ℤ) :
    (groupDelta^[t] fun z ↦ c ^ P z) m = c ^ ((intDelta^[t] P) m) :=
  groupDelta_iterate_zpow c P t m

/-- **Polynomial-to-Staircase Contradiction Lemma**:
In a virtually polycyclic group `G` with torsion-free f.g. nilpotent normal subgroup `F ◁ G` and
minimality (no nontrivial normal subgroup `K ≤ w(G)` has uniformly bounded `w`-width), no
polynomial-width curve `f : ℤ → F` with `f 0 = 1`, `f 1 ≠ 1`, bounded `w`-width, and uniformly
vanishing `D`-th differences along all dilations `m ↦ f (k * m)` can exist. -/
theorem staircase_contradiction {G : Type*} [Group G] [Group.IsVirtuallyPolycyclic G]
    {n : ℕ} {w : FreeGroup (Fin n)} (F : Subgroup G) [F.Normal] [Group.IsNilpotent F]
    (hF_tf : ∀ x : F, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ Group.verbalSubgroup G {w} →
      (∃ M : ℕ, ∀ x ∈ K, InWidth G w M x) → K = ⊥)
    {M D : ℕ} (f : ℤ → G) (hfF : ∀ m : ℤ, f m ∈ F) (hf0 : f 0 = 1) (hf1 : f 1 ≠ 1)
    (hfW : ∀ m : ℤ, InWidth G w M (f m))
    (hfD : ∀ k : ℤ, (groupDelta^[D] fun m ↦ f (k * m)) = fun _ ↦ 1) : False := by
  classical
  -- Step A: Upper central series U j of F in G; minimal j = j₀ + 1 with range(f) ⊆ U j.
  let U : ℕ → Subgroup G := fun j ↦ (Subgroup.upperCentralSeries F j).map F.subtype
  have hU_le_F : ∀ j, U j ≤ F := by rintro j _ ⟨x, _, rfl⟩; exact x.property
  have hU_norm : ∀ j, (U j).Normal := fun j ↦ by
    have hch : (Subgroup.upperCentralSeries F j).Characteristic := inferInstance
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    let e : F ≃* F :=
      { toFun := fun a ↦ ⟨g * a.val * g⁻¹, ‹F.Normal›.conj_mem a.val a.property g⟩
        invFun := fun a ↦
          ⟨g⁻¹ * a.val * g, by simpa using ‹F.Normal›.conj_mem a.val a.property g⁻¹⟩
        left_inv := fun a ↦ Subtype.ext (by group)
        right_inv := fun a ↦ Subtype.ext (by group)
        map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hy' : e y ∈ Subgroup.upperCentralSeries F j := by
      have hfix := Subgroup.Characteristic.fixed hch e⁻¹
      have : e⁻¹ (e y) ∈ Subgroup.upperCentralSeries F j := by simpa using hy
      exact (congrArg (fun S : Subgroup F ↦ e y ∈ S) hfix).mp this
    exact ⟨e y, hy', rfl⟩
  have hU0 : U 0 = ⊥ := by simp [U, Subgroup.upperCentralSeries_zero]
  obtain ⟨c, hc⟩ := Group.IsNilpotent.nilpotent' (G := F)
  have hexJ : ∃ j : ℕ, ∀ m : ℤ, f m ∈ U j :=
    ⟨c, fun m ↦ ⟨⟨f m, hfF m⟩, hc.symm ▸ Subgroup.mem_top _, rfl⟩⟩
  let j_min := Nat.find hexJ
  have hj_all : ∀ m : ℤ, f m ∈ U j_min := Nat.find_spec hexJ
  have hj_pos : 0 < j_min := by
    by_contra h0
    have hj0 : j_min = 0 := by omega
    have h1 := hj_all 1
    rw [hj0, hU0, Subgroup.mem_bot] at h1
    exact hf1 h1
  let j₀ : ℕ := j_min - 1
  have hj_eq : j₀ + 1 = j_min := by omega
  have hnot_lo : ∃ m₁ : ℤ, f m₁ ∉ U j₀ := by
    by_contra hall
    push Not at hall
    exact Nat.find_min hexJ (show j₀ < j_min by omega) hall
  obtain ⟨m₁, hm₁⟩ := hnot_lo
  -- Step B: Project f to the torsion-free abelian group B := U (j₀ + 1) / U j₀.
  have hUlo_le_hi : U j₀ ≤ U (j₀ + 1) :=
    Subgroup.map_mono (Subgroup.upperCentralSeries_mono F (Nat.le_succ j₀))
  have hUlo_norm : (U j₀).Normal := hU_norm j₀
  let B := U (j₀ + 1) ⧸ (U j₀).subgroupOf (U (j₀ + 1))
  let πB : U (j₀ + 1) →* B := QuotientGroup.mk' ((U j₀).subgroupOf (U (j₀ + 1)))
  have hB_comm : ∀ x y : B, x * y = y * x := fun x y ↦ by
    obtain ⟨⟨_, ⟨a, ha, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨⟨_, ⟨b, hb, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← commutatorElement_eq_one_iff_mul_comm]
    change QuotientGroup.mk (⟨⁅a.val, b.val⁆, _⟩ : U (j₀ + 1)) = (1 : B)
    rw [QuotientGroup.eq_one_iff]
    change ⁅a.val, b.val⁆ ∈ U j₀
    exact ⟨⁅a, b⁆, Subgroup.mem_upperCentralSeries_succ_iff.mp ha b, rfl⟩
  let instCommB : CommGroup B := { (inferInstance : Group B) with mul_comm := hB_comm }
  have hB_tf : ∀ (x : B) (k : ℕ), 0 < k → x ^ k = 1 → x = 1 := by
    intro x k hk hxk
    obtain ⟨⟨_, ⟨a, ha, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hxk
    rw [QuotientGroup.eq_one_iff]
    change a.val ∈ U j₀
    have hak : a ^ k ∈ Subgroup.upperCentralSeries F j₀ := by
      obtain ⟨y, hy, hyEq⟩ := hxk
      have : a ^ k = y := Subtype.ext (by simpa using hyEq.symm)
      exact this ▸ hy
    exact ⟨a, upperCentralSeries_torsionFree_step hF_tf j₀ a ha k hk hak, rfl⟩
  -- Step C: Minimal degree t₀ ≥ 2 with groupDelta^[t₀] fB = 1.
  let fU : ℤ → U (j₀ + 1) := fun m ↦ ⟨f m, hj_eq.symm ▸ hj_all m⟩
  let fB : ℤ → B := fun m ↦ πB (fU m)
  have hfB0 : fB 0 = 1 := by
    have : fU 0 = 1 := Subtype.ext hf0
    simp [fB, this]
  have hfBm₁ : fB m₁ ≠ 1 := by
    intro h1
    exact hm₁ ((QuotientGroup.eq_one_iff (fU m₁)).mp h1)
  have hfB_D : (groupDelta^[D] fB) = fun _ ↦ 1 := by
    have hD1 := hfD 1
    simp only [one_mul] at hD1
    have hmap := map_groupDelta_iterate πB fU D
    funext m
    have hval : ((groupDelta^[D] fU) m).val = (groupDelta^[D] f) m := by
      have hm := map_groupDelta_iterate (U (j₀ + 1)).subtype fU D
      exact congrFun hm m
    have h1 : (groupDelta^[D] fU) m = 1 := Subtype.ext (hval.trans (congrFun hD1 m))
    calc (groupDelta^[D] fB) m = πB ((groupDelta^[D] fU) m) := (congrFun hmap m).symm
      _ = 1 := by rw [h1, map_one]
  have hexT : ∃ t : ℕ, (groupDelta^[t] fB) = fun _ ↦ 1 := ⟨D, hfB_D⟩
  let t₀ := Nat.find hexT
  have ht₀_spec : (groupDelta^[t₀] fB) = fun _ ↦ 1 := Nat.find_spec hexT
  have ht₀_ge2 : 2 ≤ t₀ := by
    by_contra hlt
    have hcases : t₀ = 0 ∨ t₀ = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0] at ht₀_spec
      exact hfBm₁ (congrFun ht₀_spec m₁)
    · rw [h1] at ht₀_spec
      have hconst : ∀ m : ℤ, fB (m + 1) = fB m := fun m ↦ by
        have hm := congrFun ht₀_spec m
        simp only [Function.iterate_one, groupDelta_apply] at hm
        exact eq_of_mul_inv_eq_one hm
      have hall : ∀ m : ℤ, fB m = 1 := by
        intro m
        induction m using Int.induction_on with
        | zero => exact hfB0
        | succ k ih => rw [hconst k, ih]
        | pred k ih =>
          have h := hconst (-↑k - 1)
          rw [show (-↑k - 1 : ℤ) + 1 = -↑k by ring] at h
          rw [← h, ih]
      exact hfBm₁ (hall m₁)
  let d : ℕ := t₀ - 1
  have hd_pos : 1 ≤ d := by omega
  have hd_succ : d + 1 = t₀ := by omega
  have hconst_d : ∀ m : ℤ, (groupDelta^[d] fB) (m + 1) = (groupDelta^[d] fB) m := fun m ↦ by
    have hm := congrFun ht₀_spec m
    rw [← hd_succ, Function.iterate_succ_apply'] at hm
    exact eq_of_mul_inv_eq_one hm
  let cB : B := (groupDelta^[d] fB) 0
  have hfB_d_const : (groupDelta^[d] fB) = fun _ ↦ cB := by
    funext m
    induction m using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hconst_d k, ih]
    | pred k ih =>
      have h := hconst_d (-↑k - 1)
      rw [show (-↑k - 1 : ℤ) + 1 = -↑k by ring] at h
      rw [← h, ih]
  have hcB_ne : cB ≠ 1 := by
    intro h1
    have hspec : (groupDelta^[d] fB) = fun _ ↦ 1 := by rw [hfB_d_const, h1]
    exact Nat.find_min hexT (show d < t₀ by omega) hspec
  -- Step D: Scaling extraction g k := (groupDelta^[d] (m ↦ f (k * m))) 0 ∈ U (j₀ + 1),
  -- with πB (g k) = cB ^ (k ^ d) for all k : ℕ!
  let gU : ℤ → U (j₀ + 1) := fun k ↦ (groupDelta^[d] fun m ↦ fU (k * m)) 0
  have hgU_val : ∀ k : ℤ, (gU k).val = (groupDelta^[d] fun m ↦ f (k * m)) 0 := fun k ↦
    congrFun (map_groupDelta_iterate (U (j₀ + 1)).subtype (fun m ↦ fU (k * m)) d) 0
  have hgU_W : ∀ k : ℤ, InWidth G w (M * 2 ^ d) (gU k).val := fun k ↦ by
    rw [hgU_val k]
    exact inWidth_groupDelta_iterate (fun m ↦ hfW (k * m)) d 0
  have hgU_proj : ∀ k : ℕ, πB (gU (k : ℤ)) = cB ^ (k ^ d) := fun k ↦ by
    have h1 := congrFun (map_groupDelta_iterate πB (fun m ↦ fU ((k : ℤ) * m)) d) 0
    change πB (gU (k : ℤ)) = _
    rw [h1]
    have h2 := @groupDelta_iterate_scale_nat B instCommB k d fB
    have h3 := congrFun h2 0
    have h4 := @winProd_iterate_const B instCommB k d cB
    simpa only [fB, hfB_d_const, h4] using h3
  -- Step E: Take (d - 1)-th difference of gU to obtain y q with πB(y q) = (cB^(d!))^q!
  let S : ℤ → U (j₀ + 1) := groupDelta^[d - 1] gU
  let y : ℕ → U (j₀ + 1) := fun q ↦ S (q : ℤ) * (S 0)⁻¹
  let M₁ : ℕ := M * 2 ^ d * 2 ^ (d - 1) + M * 2 ^ d * 2 ^ (d - 1)
  have hy_W : ∀ q : ℕ, InWidth G w M₁ (y q).val := fun q ↦ by
    have hS : ∀ z : ℤ, InWidth G w (M * 2 ^ d * 2 ^ (d - 1)) (S z).val := fun z ↦ by
      have hval : (S z).val = (groupDelta^[d - 1] fun k ↦ (gU k).val) z :=
        congrFun (map_groupDelta_iterate (U (j₀ + 1)).subtype gU (d - 1)) z
      rw [hval]
      exact inWidth_groupDelta_iterate hgU_W (d - 1) z
    exact inWidth_mul (hS q) (inWidth_inv (hS 0))
  have hy_proj : ∀ q : ℕ, πB (y q) = (cB ^ d.factorial) ^ q := by
    have hS_step : ∀ m : ℤ, 0 ≤ m →
        πB (S (m + 1)) * (πB (S m))⁻¹ = cB ^ d.factorial := by
      intro m hm
      have h1 : πB (S (m + 1)) * (πB (S m))⁻¹ = (groupDelta^[d] fun k ↦ πB (gU k)) m := by
        have hm1 := congrFun (map_groupDelta_iterate πB gU (d - 1)) (m + 1)
        have hm0 := congrFun (map_groupDelta_iterate πB gU (d - 1)) m
        have hsucc : (d - 1) + 1 = d := by omega
        have hrhs : (groupDelta^[d] fun k ↦ πB (gU k)) m =
            groupDelta (groupDelta^[d - 1] fun k ↦ πB (gU k)) m := by
          conv_lhs => rw [← hsucc, Function.iterate_succ_apply']
        rw [hm1, hm0, hrhs, groupDelta_apply]
      rw [h1]
      have hagree : ∀ k : ℤ, 0 ≤ k → πB (gU k) = cB ^ (k ^ d) := fun k hk ↦ by
        lift k to ℕ using hk
        rw [hgU_proj k, ← zpow_natCast]
        norm_cast
      rw [groupDelta_iterate_eq_of_eq_on_nonneg d hagree m hm,
        @groupDelta_iterate_zpow_const B instCommB cB (fun k : ℤ ↦ k ^ d) d m,
        intDelta_iterate_pow_self d, zpow_natCast]
    intro q
    induction q with
    | zero => simp [y]
    | succ q ih =>
      have hstep := hS_step (q : ℤ) (Int.natCast_nonneg q)
      have hrel : πB (y (q + 1)) =
          (πB (S ((q : ℤ) + 1)) * (πB (S (q : ℤ)))⁻¹) * πB (y q) := by
        simp only [y, Nat.cast_add, Nat.cast_one, map_mul, map_inv]
        group
      rw [hrel, hstep, ih, pow_succ']
  let c₀ : U (j₀ + 1) := y 1
  have hc₀_not_lo : c₀.val ∉ U j₀ := by
    intro hmem
    have h1 : πB c₀ = 1 := (QuotientGroup.eq_one_iff c₀).mpr hmem
    have h2 : cB ^ d.factorial = 1 := by simpa [c₀, hy_proj 1] using h1
    exact hcB_ne (hB_tf cB d.factorial (Nat.factorial_pos d) h2)
  have hy_mod : ∀ q : ℕ, (y q).val * (c₀.val ^ q)⁻¹ ∈ U j₀ := fun q ↦ by
    have h1 : πB (y q * (c₀ ^ q)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hy_proj q, show πB c₀ = cB ^ d.factorial by
        simpa [c₀] using hy_proj 1, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff (y q * (c₀ ^ q)⁻¹)).mp h1
  -- Step F: Commutator staircase down from U (j₀ + 1) to U 1 = Z(F)!
  have hstair : ∀ (j : ℕ) (M' : ℕ) (a : G) (u : ℕ → G),
      a ∈ U (j + 1) → a ∉ U j → (∀ q : ℕ, u q ∈ U (j + 1)) →
      (∀ q : ℕ, u q * (a ^ q)⁻¹ ∈ U j) → (∀ q : ℕ, InWidth G w M' (u q)) →
      ∃ (M'' : ℕ) (a₀ : G),
        a₀ ∈ U 1 ∧ a₀ ≠ 1 ∧ ∀ q : ℕ, InWidth G w M'' (a₀ ^ q) := by
    intro j
    induction j with
    | zero =>
      intro M' a u ha ha0 _ hmod huW
      refine ⟨M', a, ha, fun h1 ↦ ha0 (h1 ▸ (U 0).one_mem), fun q ↦ ?_⟩
      have hq := hmod q
      rw [hU0, Subgroup.mem_bot] at hq
      have heq : u q = a ^ q := eq_of_mul_inv_eq_one hq
      exact heq ▸ huW q
    | succ j ih =>
      intro M' a u ha ha_not hu_mem hmod huW
      obtain ⟨aF, haF, rfl⟩ := ha
      have hex_g : ∃ g : F, ⁅aF, g⁆ ∉ Subgroup.upperCentralSeries F j := by
        by_contra hall
        push Not at hall
        exact ha_not ⟨aF, Subgroup.mem_upperCentralSeries_succ_iff.mpr hall, rfl⟩
      obtain ⟨g, hg⟩ := hex_g
      let a' : G := ⁅aF.val, g.val⁆
      let u' : ℕ → G := fun q ↦ ⁅u q, g.val⁆
      have ha'_mem : a' ∈ U (j + 1) :=
        ⟨⁅aF, g⁆, Subgroup.mem_upperCentralSeries_succ_iff.mp haF g, rfl⟩
      have ha'_not : a' ∉ U j := by
        rintro ⟨x, hx, hxe⟩
        have hxeq : ⁅aF, g⁆ = x := Subtype.ext hxe.symm
        exact hg (hxeq ▸ hx)
      have hu'_mem : ∀ q : ℕ, u' q ∈ U (j + 1) := fun q ↦ by
        obtain ⟨uF, huF, huEq⟩ := hu_mem q
        refine ⟨⁅uF, g⁆, Subgroup.mem_upperCentralSeries_succ_iff.mp huF g, ?_⟩
        simp [u', huEq]
      have hu'_mod : ∀ q : ℕ, u' q * (a' ^ q)⁻¹ ∈ U j := fun q ↦ by
        obtain ⟨uF, huF, huEq⟩ := hu_mem q
        have huEq' : uF.val = u q := huEq
        have hdiff_in : uF * (aF ^ q)⁻¹ ∈ Subgroup.upperCentralSeries F (j + 1) := by
          obtain ⟨dF, hdF, hdEq⟩ := hmod q
          have hdEq' : dF.val = u q * (aF.val ^ q)⁻¹ := hdEq
          have : uF * (aF ^ q)⁻¹ = dF := Subtype.ext (by simp [huEq', hdEq'])
          exact this ▸ hdF
        -- Commutator with g is a homomorphism on U(j+2)/U(j+1) into U(j+1)/U(j)!
        have hhom_comm : ∀ (x y : F), x ∈ Subgroup.upperCentralSeries F (j + 2) →
            y ∈ Subgroup.upperCentralSeries F (j + 2) →
            ⁅x * y, g⁆ * (⁅x, g⁆ * ⁅y, g⁆)⁻¹ ∈
              Subgroup.upperCentralSeries F j := by
          intro x y _ hy
          have h1 : ⁅x * y, g⁆ = ⁅x, ⁅y, g⁆⁆ * ⁅y, g⁆ * ⁅x, g⁆ := by
            simp only [commutatorElement_def]; group
          have h2 : ⁅x * y, g⁆ * (⁅x, g⁆ * ⁅y, g⁆)⁻¹ =
              ⁅x, ⁅y, g⁆⁆ * (⁅y, g⁆ * ⁅x, g⁆ * ⁅y, g⁆⁻¹ * ⁅x, g⁆⁻¹) := by
            rw [h1]; group
          rw [h2]
          have hy1 : ⁅y, g⁆ ∈ Subgroup.upperCentralSeries F (j + 1) :=
            Subgroup.mem_upperCentralSeries_succ_iff.mp hy g
          have hcomm1 : ⁅x, ⁅y, g⁆⁆ ∈ Subgroup.upperCentralSeries F j := by
            have hc := Subgroup.mem_upperCentralSeries_succ_iff.mp hy1 x
            have hinv : ⁅x, ⁅y, g⁆⁆ = ⁅⁅y, g⁆, x⁆⁻¹ := by
              simp only [commutatorElement_def]; group
            rw [hinv]
            exact (Subgroup.upperCentralSeries F j).inv_mem hc
          have hcomm2 : ⁅⁅y, g⁆, ⁅x, g⁆⁆ ∈ Subgroup.upperCentralSeries F j :=
            Subgroup.mem_upperCentralSeries_succ_iff.mp hy1 ⁅x, g⁆
          exact (Subgroup.upperCentralSeries F j).mul_mem hcomm1
            (by simpa only [commutatorElement_def] using hcomm2)
        have hpow_comm : ∀ t : ℕ,
            ⁅aF ^ t, g⁆ * (⁅aF, g⁆ ^ t)⁻¹ ∈ Subgroup.upperCentralSeries F j := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            have hstep := hhom_comm (aF ^ t) aF
              ((Subgroup.upperCentralSeries F (j + 2)).pow_mem haF t) haF
            have hrel : ⁅aF ^ (t + 1), g⁆ * (⁅aF, g⁆ ^ (t + 1))⁻¹ =
                (⁅aF ^ t * aF, g⁆ * (⁅aF ^ t, g⁆ * ⁅aF, g⁆)⁻¹) *
                (⁅aF ^ t, g⁆ * ⁅aF, g⁆ * (⁅aF, g⁆ ^ t * ⁅aF, g⁆)⁻¹) := by
              rw [pow_succ, pow_succ]; group
            have hrel2 : ⁅aF ^ t, g⁆ * ⁅aF, g⁆ * (⁅aF, g⁆ ^ t * ⁅aF, g⁆)⁻¹ =
                ⁅aF ^ t, g⁆ * (⁅aF, g⁆ ^ t)⁻¹ := by group
            rw [hrel, hrel2]
            exact (Subgroup.upperCentralSeries F j).mul_mem hstep iht
        have hu_split := hhom_comm (uF * (aF ^ q)⁻¹) (aF ^ q)
          (Subgroup.upperCentralSeries_mono F (Nat.le_succ (j + 1)) hdiff_in)
          ((Subgroup.upperCentralSeries F (j + 2)).pow_mem haF q)
        rw [inv_mul_cancel_right] at hu_split
        have hdiff_comm : ⁅uF * (aF ^ q)⁻¹, g⁆ ∈ Subgroup.upperCentralSeries F j :=
          Subgroup.mem_upperCentralSeries_succ_iff.mp hdiff_in g
        have hcomb : ⁅uF, g⁆ * (⁅aF, g⁆ ^ q)⁻¹ ∈ Subgroup.upperCentralSeries F j := by
          have hrel : ⁅uF, g⁆ * (⁅aF, g⁆ ^ q)⁻¹ =
              (⁅uF, g⁆ * (⁅uF * (aF ^ q)⁻¹, g⁆ * ⁅aF ^ q, g⁆)⁻¹) *
              (⁅uF * (aF ^ q)⁻¹, g⁆ * (⁅aF ^ q, g⁆ * (⁅aF, g⁆ ^ q)⁻¹)) := by group
          rw [hrel]
          exact (Subgroup.upperCentralSeries F j).mul_mem hu_split
            ((Subgroup.upperCentralSeries F j).mul_mem hdiff_comm (hpow_comm q))
        refine ⟨⁅uF, g⁆ * (⁅aF, g⁆ ^ q)⁻¹, hcomb, ?_⟩
        change ⁅uF, g⁆.val * (⁅aF, g⁆.val ^ q)⁻¹ = ⁅u q, g.val⁆ * (⁅aF.val, g.val⁆ ^ q)⁻¹
        have hc1 : ⁅uF, g⁆.val = ⁅u q, g.val⁆ := by
          simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, huEq']
        have hc2 : ⁅aF, g⁆.val = ⁅aF.val, g.val⁆ := by
          simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
        rw [hc1, hc2]
      exact ih (M' + M') a' u' ha'_mem ha'_not hu'_mem hu'_mod fun q ↦ inWidth_comm (huW q) g.val
  obtain ⟨M'', a₀, ha₀_mem, ha₀_ne, ha₀_pow⟩ :=
    hstair j₀ M₁ c₀.val (fun q ↦ (y q).val) c₀.property hc₀_not_lo (fun q ↦
        (y q).property) hy_mod hy_W
  -- Step G: K := normalClosure {a₀} is nontrivial, normal in G, ≤ U 1 ⊓ W, abelian & f.g.,
  -- hence has uniformly bounded w-width, contradicting hmin!
  have ha₀_zpow : ∀ z : ℤ, InWidth G w M'' (a₀ ^ z) := fun z ↦ by
    cases z with
    | ofNat q => simpa using ha₀_pow q
    | negSucc q =>
      rw [zpow_negSucc]
      exact inWidth_inv (ha₀_pow (q + 1))
  let K : Subgroup G := Subgroup.normalClosure ({a₀} : Set G)
  have hK_norm : K.Normal := Subgroup.normalClosure_normal
  have hK_le_U1 : K ≤ U 1 := by
    have : (U 1).Normal := hU_norm 1
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ha₀_mem)
  have hK_le_W : K ≤ Group.verbalSubgroup G {w} :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr
      (inWidth_mem_verbalSubgroup (by simpa using ha₀_pow 1)))
  have hK_ab : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
    intro x hx y hy
    obtain ⟨xF, hxF, rfl⟩ := hK_le_U1 hx
    obtain ⟨yF, hyF, rfl⟩ := hK_le_U1 hy
    have hc := Subgroup.mem_upperCentralSeries_succ_iff.mp hxF yF
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot,
      commutatorElement_eq_one_iff_mul_comm] at hc
    exact congrArg Subtype.val hc
  -- Every element of K = normalClosure {a₀} is a product of conjugates of a₀^z;
  -- since K is f.g. and abelian, finitely many conjugates generate K!
  have hK_fg : Group.FG K := fg_subgroup_of_isVirtuallyPolycyclic K
  obtain ⟨S_K, hS_K_gen, hS_K_fin⟩ := Group.fg_iff.mp hK_fg
  have hK_finConj : ∀ x ∈ K, ∃ L : List G,
      x ∈ Subgroup.closure (Set.image (fun g : G ↦ g * a₀ * g⁻¹) {g | g ∈ L}) := by
    let N₀ : Subgroup G :=
      { carrier := {x : G | ∃ L : List G,
          x ∈ Subgroup.closure (Set.image (fun g : G ↦ g * a₀ * g⁻¹) {g | g ∈ L})}
        one_mem' := ⟨[], Subgroup.one_mem _⟩
        mul_mem' := by
          rintro x y ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
          refine ⟨L₁ ++ L₂, Subgroup.mul_mem _ ?_ ?_⟩
          · exact Subgroup.closure_mono
              (Set.image_mono fun g hg ↦ List.mem_append_left L₂ hg) h₁
          · exact Subgroup.closure_mono
              (Set.image_mono fun g hg ↦ List.mem_append_right L₁ hg) h₂
        inv_mem' := by
          rintro x ⟨L, hL⟩
          exact ⟨L, Subgroup.inv_mem _ hL⟩ }
    have hN₀_norm : N₀.Normal := by
      refine ⟨fun x hx h ↦ ?_⟩
      obtain ⟨L, hL⟩ := hx
      refine ⟨L.map (h * ·), ?_⟩
      have hmap : (Subgroup.closure (Set.image (fun g : G ↦ g * a₀ * g⁻¹) {g | g ∈ L})).map
          (MulAut.conj h).toMonoidHom ≤
          Subgroup.closure (Set.image (fun g : G ↦ g * a₀ * g⁻¹) {g | g ∈ L.map (h * ·)}) := by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine Subgroup.subset_closure ⟨h * g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
      exact hmap ⟨x, hL, rfl⟩
    have hK_le_N₀ : K ≤ N₀ :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr
        ⟨[1], Subgroup.subset_closure ⟨1, by simp, by simp⟩⟩)
    exact fun x hx ↦ hK_le_N₀ hx
  choose Ls hLs using fun s : K ↦ hK_finConj s.val s.property
  let S_K_fin : Finset K := hS_K_fin.toFinset
  let L_all : List G := S_K_fin.toList.flatMap Ls
  have hK_le_clos : K ≤
      Subgroup.closure (Set.image (fun g : G ↦ g * a₀ * g⁻¹) {g | g ∈ L_all}) := by
    intro x hx
    have hxS : (⟨x, hx⟩ : K) ∈ Subgroup.closure S_K :=
      hS_K_gen.symm ▸ Subgroup.mem_top _
    have hmap : (Subgroup.closure S_K).map K.subtype ≤
        Subgroup.closure (Set.image (fun g : G ↦ g * a₀ * g⁻¹) {g | g ∈ L_all}) := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨s, hs, rfl⟩
      refine Subgroup.closure_mono (Set.image_mono fun g hg ↦ ?_) (hLs s)
      simp only [Set.mem_ofPred_eq, L_all, List.mem_flatMap]
      exact ⟨s, Finset.mem_toList.mpr (hS_K_fin.mem_toFinset.mpr hs), hg⟩
    exact hmap ⟨⟨x, hx⟩, hxS, rfl⟩
  have hclos_width : ∀ (L : List G) (x : G),
      x ∈ Subgroup.closure (Set.image (fun g : G ↦ g * a₀ * g⁻¹) {g | g ∈ L}) →
      InWidth G w (L.length * M'') x := by
    intro L
    induction L with
    | nil =>
      intro x hx
      have hbot :
          Subgroup.closure (Set.image (fun g : G ↦ g * a₀ * g⁻¹) {g | g ∈ ([] : List G)}) =
          ⊥ := by simp
      rw [hbot, Subgroup.mem_bot] at hx
      simp [hx]
    | cons g t ih =>
      intro x hx
      let S_t := Subgroup.closure (Set.image (fun g' : G ↦ g' * a₀ * g'⁻¹) {g' | g' ∈ t})
      have hconj_K : ∀ g' : G, g' * a₀ * g'⁻¹ ∈ K := fun g' ↦
        hK_norm.conj_mem a₀ (Subgroup.subset_normalClosure (Set.mem_singleton a₀)) g'
      have hSt_le_K : S_t ≤ K := by
        rw [Subgroup.closure_le]
        rintro _ ⟨g', _, rfl⟩
        exact hconj_K g'
      have hle :
          Subgroup.closure (Set.image (fun g' : G ↦ g' * a₀ * g'⁻¹) {g' | g' ∈ g :: t}) ≤
          { carrier := {y : G | ∃ z : ℤ, ∃ u ∈ S_t, (g * a₀ * g⁻¹) ^ z * u = y}
            one_mem' := ⟨0, 1, S_t.one_mem, by simp⟩
            mul_mem' := by
              rintro _ _ ⟨z₁, u₁, hu₁, rfl⟩ ⟨z₂, u₂, hu₂, rfl⟩
              have hcomm : u₁ * (g * a₀ * g⁻¹) ^ z₂ = (g * a₀ * g⁻¹) ^ z₂ * u₁ :=
                hK_ab u₁ (hSt_le_K hu₁) _ (K.zpow_mem (hconj_K g) z₂)
              refine ⟨z₁ + z₂, u₁ * u₂, S_t.mul_mem hu₁ hu₂, ?_⟩
              calc (g * a₀ * g⁻¹) ^ (z₁ + z₂) * (u₁ * u₂)
                  = (g * a₀ * g⁻¹) ^ z₁ * ((g * a₀ * g⁻¹) ^ z₂ * u₁) * u₂ := by
                    rw [zpow_add]; group
                _ = (g * a₀ * g⁻¹) ^ z₁ * (u₁ * (g * a₀ * g⁻¹) ^ z₂) * u₂ := by
                    rw [hcomm]
                _ = ((g * a₀ * g⁻¹) ^ z₁ * u₁) * ((g * a₀ * g⁻¹) ^ z₂ * u₂) := by group
            inv_mem' := by
              rintro _ ⟨z, u, hu, rfl⟩
              have hcomm :
                  u⁻¹ * (g * a₀ * g⁻¹) ^ (-z) = (g * a₀ * g⁻¹) ^ (-z) * u⁻¹ :=
                hK_ab u⁻¹ (K.inv_mem (hSt_le_K hu)) _ (K.zpow_mem (hconj_K g) (-z))
              refine ⟨-z, u⁻¹, S_t.inv_mem hu, ?_⟩
              rw [mul_inv_rev, ← zpow_neg, hcomm] } := by
        rw [Subgroup.closure_le]
        rintro _ ⟨g', hg', rfl⟩
        simp only [Set.mem_ofPred_eq, List.mem_cons] at hg'
        rcases hg' with rfl | hgt
        · exact ⟨1, 1, S_t.one_mem, by simp⟩
        · exact ⟨0, g' * a₀ * g'⁻¹, Subgroup.subset_closure ⟨g', hgt, rfl⟩, by simp⟩
      obtain ⟨z, u, hu, rfl⟩ := hle hx
      have hzW : InWidth G w M'' ((g * a₀ * g⁻¹) ^ z) := by
        have hpow : (g * a₀ * g⁻¹) ^ z = g * a₀ ^ z * g⁻¹ := by simp
        rw [hpow]
        exact inWidth_conj (ha₀_zpow z) g
      have hmul := inWidth_mul hzW (ih u hu)
      have hlen : M'' + t.length * M'' = (g :: t).length * M'' := by
        simp [Nat.succ_mul, add_comm]
      exact hlen ▸ hmul
  have hK_bot : K = ⊥ := hmin K hK_norm hK_le_W
    ⟨L_all.length * M'', fun x hx ↦ hclos_width L_all x (hK_le_clos hx)⟩
  have ha₀_K : a₀ ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton a₀)
  rw [hK_bot, Subgroup.mem_bot] at ha₀_K
  exact ha₀_ne ha₀_K

end AbelianScalingAndStaircase

end PaperLib

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Gaussian Binomial Upper Bounds on Subgroups of Finite $p$-Groups

Among all finite groups of prime-power order $p^a$, elementary abelian $p$-groups maximize the
number of subgroups of every prescribed order $p^k$ and of every prescribed index $p^k$. Following
Philip Hall and Aner Shalev, this module proves the Gaussian $q$-binomial upper bounds on subgroup
counts of arbitrary finite $p$-groups and establishes both their exact attainment on elementary
abelian $p$-groups and their strictness on non-elementary cyclic $p$-groups:

1. **Homomorphisms into prime-order commutative groups**: for a prime $p$, any finite group $P$ of
   order $|P| = p^a$, and any finite commutative group $Z$ of order $|Z| = p$, restricting along a
   central subgroup of order $p$ bounds $|\mathrm{Hom}(P, Z)| \le p^a$
   (`IsPGroup.natCard_monoidHom_le_of_natCard_eq_prime`).
2. **Hall–Shalev Gaussian binomial subgroup bounds**: for a prime $p$, any finite group $P$ of
   order $|P| = p^a$, and any $k \in \mathbb{N}$, splitting subgroups of order $p^{k+1}$ according
   to whether they contain a prime-order central subgroup $Z_0 \le Z(P)$ and parameterizing each
   complement fiber over $Q \le P / Z_0$ by homomorphisms $H_0 \to Z_0$ yields
   $|\{H \le P \mid |H| = p^k\}| \le \binom{a}{k}_p$
   (`IsPGroup.natCard_subgroup_natCard_eq_le_qBinom`),
   $|\{H \le P \mid [P : H] = p^k\}| \le \binom{a}{k}_p$
   (`IsPGroup.natCard_subgroup_index_eq_le_qBinom`), and the total subgroup bound
   $|\mathrm{Sub}(P)| \le \sum_{k=0}^a \binom{a}{k}_p$
   (`IsPGroup.natCard_subgroup_le_sum_qBinom`).
3. **Exact attainment on elementary abelian $p$-groups and strictness on
   $\mathbb{Z} / 4\mathbb{Z}$**: transporting subgroups of $(\mathbb{Z} / p\mathbb{Z})^a$ across
   `MulEquiv.funMultiplicative`, `AddSubgroup.toSubgroup`, and `AddSubgroup.toZModSubmodule` to
   subspaces of `Fin a → ZMod p` proves exact equality at every order $p^k$ and for the total
   subgroup lattice (`Subgroup.natCard_elemAbelian_natCard_eq`,
   `Subgroup.natCard_subgroup_elemAbelian`), whereas the cyclic group `Multiplicative (ZMod 4)` of
   order $2^2 = 4$ has a unique subgroup of order $2$, strictly below $\binom{2}{1}_2 = 3$
   (`Subgroup.natCard_subgroup_zmod_four_eq_one`,
   `Subgroup.natCard_subgroup_zmod_four_lt_qBinom`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `IsPGroup.natCard_monoidHom_le_of_natCard_eq_prime`: upper bound $|\mathrm{Hom}(P, Z)| \le p^a$
  for $|P| = p^a$ and commutative $|Z| = p$.
- `IsPGroup.natCard_subgroup_natCard_eq_le_qBinom`: Hall–Shalev upper bound
  $|\{H \le P \mid |H| = p^k\}| \le \binom{a}{k}_p$ for $|P| = p^a$.
- `IsPGroup.natCard_subgroup_index_eq_le_qBinom`: dual index upper bound
  $|\{H \le P \mid [P : H] = p^k\}| \le \binom{a}{k}_p$ for $|P| = p^a$.
- `IsPGroup.natCard_subgroup_le_sum_qBinom`: total subgroup lattice bound
  $|\mathrm{Sub}(P)| \le \sum_{k=0}^a \binom{a}{k}_p$ for $|P| = p^a$.
- `Subgroup.natCard_elemAbelian_natCard_eq`, `Subgroup.natCard_subgroup_elemAbelian`: exact
  Gaussian binomial subgroup counts on `Fin a → Multiplicative (ZMod p)`.
- `Subgroup.natCard_subgroup_zmod_four_eq_one`, `Subgroup.natCard_subgroup_zmod_four_lt_qBinom`:
  strict inequality witness $1 < 3 = \binom{2}{1}_2$ on `Multiplicative (ZMod 4)` at $k = 1$.

## References

- P. Hall, *A contribution to the theory of groups of prime-power order*, Proc. London Math. Soc.
  (2) **36** (1934), 29–95, `doi:10.1112/plms/s2-36.1.29`.
- A. Mann and A. Shalev, *Simple groups, maximal subgroups, and probabilistic aspects of profinite
  groups*, Israel J. Math. **96** (1996), 449–468, `doi:10.1007/bf02937317`.
- R. P. Stanley, *Enumerative Combinatorics, Vol. 1*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
* Pablo Spiga, *An explicit upper bound on the number of subgroups of a finite group*,
  arXiv:2210.02972 (2022) (source licensed under CC BY 4.0).

## Tags

p-group, subgroup count, Gaussian binomial coefficient, elementary abelian group
-/

public section

section Helpers

private lemma subgroup_eq_bot_of_natCard_le_one {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : Nat.card H ≤ 1) : H = ⊥ := by
  have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp hH
  refine (Subgroup.eq_bot_iff_forall H).mpr fun x hx ↦ ?_
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) (1 : H))

private lemma natCard_subgroup_natCard_eq_one_le_one {P : Type*} [Group P] [Finite P] :
    Nat.card {H : Subgroup P // Nat.card H = 1} ≤ 1 := by
  have : Finite (Subgroup P) := Finite.of_injective SetLike.coe SetLike.coe_injective
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun H₁ H₂ ↦ Subtype.ext ?_⟩
  rw [subgroup_eq_bot_of_natCard_le_one H₁.property.le, subgroup_eq_bot_of_natCard_le_one
      H₂.property.le]

private lemma natCard_le_mul_of_fiber_le {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (m : ℕ) (hf : ∀ b : β, Nat.card {a : α // f a = b} ≤ m) :
    Nat.card α ≤ m * Nat.card β := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  classical
  calc Nat.card α
      = Nat.card (Σ b : β, {a : α // f a = b}) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = ∑ b : β, Nat.card {a : α // f a = b} := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ ≤ ∑ _b : β, m := Finset.sum_le_sum fun b _ ↦ hf b
    _ = m * Nat.card β := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

private lemma exists_central_subgroup_natCard_eq_prime {p a : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p ^ (a + 1)) :
    ∃ Z : Subgroup P, Z ≤ Subgroup.center P ∧ Z.Normal ∧
      Nat.card Z = p ∧ Nat.card (P ⧸ Z) = p ^ a := by
  have : Fact p.Prime := ⟨hp⟩
  have hP_pgroup : IsPGroup p P := IsPGroup.of_card hP
  have hlt : 1 < Nat.card P := by
    rw [hP, pow_succ]
    exact lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_left p (pow_pos hp.pos a))
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hlt
  obtain ⟨Z, hZ_le, hZ_norm, hZ_card⟩ :=
    hP_pgroup.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
  have hquot : Nat.card (P ⧸ Z) = p ^ a := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hP, hZ_card, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
  exact ⟨Z, hZ_le.trans inf_le_right, hZ_norm, hZ_card, hquot⟩

private lemma natCard_subgroup_eq_sum_natCard_eq {p a : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p ^ a) :
    Nat.card (Subgroup P) =
      ∑ k ∈ Finset.range (a + 1), Nat.card {H : Subgroup P // Nat.card H = p ^ k} := by
  have : Finite (Subgroup P) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have hex : ∀ H : Subgroup P, ∃ k ≤ a, Nat.card H = p ^ k := fun H ↦ by
    have hdvd : Nat.card H ∣ p ^ a := hP ▸ Subgroup.card_subgroup_dvd_card H
    exact (Nat.dvd_prime_pow hp).mp hdvd
  let idx : Subgroup P → Fin (a + 1) := fun H ↦
    ⟨Classical.choose (hex H), Nat.lt_succ_of_le (Classical.choose_spec (hex H)).1⟩
  have hidx_eq : ∀ (H : Subgroup P) (i : Fin (a + 1)),
      idx H = i ↔ Nat.card H = p ^ (i : ℕ) := by
    intro H i
    have hspec : Nat.card H = p ^ (idx H : ℕ) := (Classical.choose_spec (hex H)).2
    refine ⟨fun h ↦ by rw [← h, hspec], fun h ↦ Fin.ext ?_⟩
    exact Nat.pow_right_injective hp.one_lt (hspec.symm.trans h)
  cases nonempty_fintype (Subgroup P)
  classical
  calc Nat.card (Subgroup P)
      = Nat.card (Σ i : Fin (a + 1), {H : Subgroup P // idx H = i}) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv idx)).symm
    _ = ∑ i : Fin (a + 1), Nat.card {H : Subgroup P // idx H = i} := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = ∑ i : Fin (a + 1), Nat.card {H : Subgroup P // Nat.card H = p ^ (i : ℕ)} := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ hidx_eq H i)
    _ = ∑ k ∈ Finset.range (a + 1), Nat.card {H : Subgroup P // Nat.card H = p ^ k} :=
        Fin.sum_univ_eq_sum_range (fun k ↦ Nat.card {H : Subgroup P // Nat.card H = p ^ k}) (a + 1)

end Helpers

namespace IsPGroup

section UpperBounds

/-- For a prime $p$, a finite group $P$ of order $|P| = p^a$, and a finite commutative group $Z$ of
order $|Z| = p$, the number of group homomorphisms $P \to Z$ is at most $p^a$. -/
theorem natCard_monoidHom_le_of_natCard_eq_prime {p a : ℕ} (hp : p.Prime)
    {P Z : Type*} [Group P] [Finite P] [CommGroup Z] [Finite Z]
    (hP : Nat.card P = p ^ a) (hZ : Nat.card Z = p) :
    Nat.card (P →* Z) ≤ p ^ a := by
  induction a generalizing P with
  | zero =>
    have : Finite (P →* Z) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp (by simpa using hP.le)
    have hsub : Subsingleton (P →* Z) :=
      ⟨fun f₁ f₂ ↦ DFunLike.ext f₁ f₂ fun x ↦ by
        rw [Subsingleton.elim x 1, map_one, map_one]⟩
    rw [pow_zero]
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  | succ a ih =>
    have : Finite (P →* Z) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    -- Step 1: Extract a central subgroup `N` of order `p` and quotient `P ⧸ N` of order `p ^ a`.
    obtain ⟨N, -, hN_norm, hN_card, hPN_card⟩ := exists_central_subgroup_natCard_eq_prime hp hP
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic N := isCyclic_of_prime_card hN_card
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N)
    -- Step 2: Bound `|Hom(N, Z)| ≤ p` by evaluating at a generator of the cyclic group `N`.
    have hNZ_le : Nat.card (N →* Z) ≤ p := by
      have hinj : Function.Injective (fun f : N →* Z ↦ f g) := by
        intro f₁ f₂ hf
        change f₁ g = f₂ g at hf
        ext x
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        rw [map_zpow, map_zpow, hf]
      exact (Nat.card_le_card_of_injective _ hinj).trans hZ.le
    -- Step 3: Restrict along `N ↪ P`; bound kernel via `(P ⧸ N) →* Z` and range via `N →* Z`.
    let res : (P →* Z) →* (N →* Z) :=
      { toFun := fun f ↦ f.comp N.subtype
        map_one' := by ext; rfl
        map_mul' := fun _ _ ↦ by ext; rfl }
    have : Finite (N →* Z) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hker_le : Nat.card res.ker ≤ p ^ a := by
      let liftKer : ((P ⧸ N) →* Z) → res.ker := fun ψ ↦
        ⟨ψ.comp (QuotientGroup.mk' N), MonoidHom.mem_ker.mpr <| by
          ext x
          change ψ (QuotientGroup.mk' N x.val) = 1
          rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x.val).mpr x.property, map_one]⟩
      have hsurj : Function.Surjective liftKer := by
        rintro ⟨f, hf⟩
        have hfN : ∀ n ∈ N, f n = 1 := fun n hn ↦
          DFunLike.congr_fun (MonoidHom.mem_ker.mp hf) ⟨n, hn⟩
        refine ⟨QuotientGroup.lift N f (fun n hn ↦ MonoidHom.mem_ker.mpr (hfN n hn)), ?_⟩
        ext x
        rfl
      have : Finite ((P ⧸ N) →* Z) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      exact (Nat.card_le_card_of_surjective liftKer hsurj).trans (ih hPN_card)
    have hran_le : Nat.card res.range ≤ p :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hNZ_le
    calc Nat.card (P →* Z)
        = Nat.card res.ker * res.ker.index := (Subgroup.card_mul_index res.ker).symm
      _ = Nat.card res.ker * Nat.card res.range := by rw [Subgroup.index_ker]
      _ ≤ p ^ a * p := Nat.mul_le_mul hker_le hran_le
      _ = p ^ (a + 1) := (pow_succ p a).symm

private lemma natCard_fiber_not_le_center_le_pow {p k : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] {Z : Subgroup P} [Z.Normal]
    (hZ_center : Z ≤ Subgroup.center P) (hZ_card : Nat.card Z = p)
    (Q : Subgroup (P ⧸ Z)) :
    Nat.card {H : Subgroup P //
      (Nat.card H = p ^ (k + 1) ∧ H ⊓ Z = ⊥) ∧ H.map (QuotientGroup.mk' Z) = Q} ≤
      p ^ (k + 1) := by
  let π := QuotientGroup.mk' Z
  let Fiber := {H : Subgroup P // (Nat.card H = p ^ (k + 1) ∧ H ⊓ Z = ⊥) ∧ H.map π = Q}
  rcases isEmpty_or_nonempty Fiber with hemp | hne
  · simp
  · obtain ⟨H₀⟩ := hne
    let K₀ : Subgroup P := H₀.val
    have hK₀_card : Nat.card K₀ = p ^ (k + 1) := H₀.property.1.1
    have hK₀_map : K₀.map π = Q := H₀.property.2
    let _ : CommGroup ↥Z :=
      { Subgroup.toGroup Z with
        mul_comm := fun x y ↦ Subtype.ext <| by
          change (x : P) * (y : P) = (y : P) * (x : P)
          exact Subgroup.mem_center_iff.mp (hZ_center y.property) x.val }
    -- Step 1: Each complement `H` over `Q` matches each `x ∈ K₀` with a unique twist `z ∈ Z`.
    have hex_uniq : ∀ (H : Fiber) (x : K₀), ∃! z : Z, (x : P) * (z : P) ∈ H.val := by
      intro H x
      have hx_map : π x ∈ H.val.map π := by
        rw [H.property.2, ← hK₀_map]
        exact Subgroup.mem_map_of_mem π x.property
      obtain ⟨y, hyH, hyx⟩ := Subgroup.mem_map.mp hx_map
      have hzZ : (x : P)⁻¹ * y ∈ Z := by
        rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker, map_mul, map_inv]
        change (π x)⁻¹ * π y = 1
        rw [hyx, inv_mul_cancel]
      refine ⟨⟨(x : P)⁻¹ * y, hzZ⟩, ?_, ?_⟩
      · simpa using hyH
      · intro z hz
        have hdiff_H : (z : P)⁻¹ * ((x : P)⁻¹ * y) ∈ H.val := by
          have hmem : ((x : P) * (z : P))⁻¹ * y ∈ H.val := mul_mem (inv_mem hz) hyH
          rwa [mul_inv_rev, mul_assoc] at hmem
        have hdiff_Z : (z : P)⁻¹ * ((x : P)⁻¹ * y) ∈ Z := mul_mem (inv_mem z.property) hzZ
        have hbot : (z : P)⁻¹ * ((x : P)⁻¹ * y) ∈ (⊥ : Subgroup P) := by
          rw [← H.property.1.2]
          exact ⟨hdiff_H, hdiff_Z⟩
        exact Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hbot))
    -- Step 2: Centrality of `Z` makes the twist map `x ↦ φ_H(x)` a group homomorphism `K₀ →* Z`.
    let toHom : Fiber → (K₀ →* Z) := fun H ↦
      { toFun := fun x ↦ Classical.choose (hex_uniq H x)
        map_one' := ((hex_uniq H 1).unique (by simp [one_mem])
          (Classical.choose_spec (hex_uniq H 1)).1).symm
        map_mul' := fun x₁ x₂ ↦ by
          let z₁ := Classical.choose (hex_uniq H x₁)
          let z₂ := Classical.choose (hex_uniq H x₂)
          have hz₁ : (x₁ : P) * (z₁ : P) ∈ H.val := (Classical.choose_spec (hex_uniq H x₁)).1
          have hz₂ : (x₂ : P) * (z₂ : P) ∈ H.val := (Classical.choose_spec (hex_uniq H x₂)).1
          have hprod : ((x₁ * x₂ : K₀) : P) * ((z₁ * z₂ : Z) : P) ∈ H.val := by
            have hcomm : (x₂ : P) * (z₁ : P) = (z₁ : P) * (x₂ : P) :=
              Subgroup.mem_center_iff.mp (hZ_center z₁.property) (x₂ : P)
            have heq : ((x₁ * x₂ : K₀) : P) * ((z₁ * z₂ : Z) : P) =
                ((x₁ : P) * (z₁ : P)) * ((x₂ : P) * (z₂ : P)) := by
              calc ((x₁ : P) * (x₂ : P)) * ((z₁ : P) * (z₂ : P))
                  = (x₁ : P) * ((x₂ : P) * (z₁ : P)) * (z₂ : P) := by simp [mul_assoc]
                _ = ((x₁ : P) * (z₁ : P)) * ((x₂ : P) * (z₂ : P)) := by
                    rw [hcomm]; simp [mul_assoc]
            rw [heq]
            exact mul_mem hz₁ hz₂
          exact ((hex_uniq H (x₁ * x₂)).unique hprod
            (Classical.choose_spec (hex_uniq H (x₁ * x₂))).1).symm }
    -- Step 3: `toHom` is injective, so `|Fiber| ≤ |Hom(K₀, Z)| ≤ p ^ (k + 1)`.
    have hinj : Function.Injective toHom := by
      intro H₁ H₂ hφ
      have hsub : ∀ (A B : Fiber), toHom A = toHom B → A.val ≤ B.val := by
        intro A B hAB y hyA
        have hy_map : π y ∈ K₀.map π := by
          rw [hK₀_map, ← A.property.2]
          exact Subgroup.mem_map_of_mem π hyA
        obtain ⟨x, hxK₀, hxy⟩ := Subgroup.mem_map.mp hy_map
        have hzZ : x⁻¹ * y ∈ Z := by
          rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
        let z : Z := ⟨x⁻¹ * y, hzZ⟩
        have hxz : ((⟨x, hxK₀⟩ : K₀) : P) * (z : P) = y := mul_inv_cancel_left x y
        have hz_eq : z = toHom A ⟨x, hxK₀⟩ :=
          (Classical.choose_spec (hex_uniq A ⟨x, hxK₀⟩)).2 z (by dsimp only; rw [hxz]; exact hyA)
        rw [hAB] at hz_eq
        have hmemB : ((⟨x, hxK₀⟩ : K₀) : P) * (toHom B ⟨x, hxK₀⟩ : P) ∈ B.val :=
          (Classical.choose_spec (hex_uniq B ⟨x, hxK₀⟩)).1
        rwa [← hz_eq, hxz] at hmemB
      exact Subtype.ext (le_antisymm (hsub H₁ H₂ hφ) (hsub H₂ H₁ hφ.symm))
    have : Finite (K₀ →* Z) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    exact (Nat.card_le_card_of_injective toHom hinj).trans
      (natCard_monoidHom_le_of_natCard_eq_prime hp hK₀_card hZ_card)

private lemma natCard_subgroups_containing_central_le {p k : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] {Z : Subgroup P} [Z.Normal]
    (hZ_card : Nat.card Z = p) :
    Nat.card {H : {H : Subgroup P // Nat.card H = p ^ (k + 1)} // Z ≤ H.val} ≤
      Nat.card {Q : Subgroup (P ⧸ Z) // Nat.card Q = p ^ k} := by
  have : Finite (Subgroup P) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Finite (Subgroup (P ⧸ Z)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let π := QuotientGroup.mk' Z
  let S := {H : Subgroup P // Nat.card H = p ^ (k + 1)}
  have hmap_card : ∀ H : {H : S // Z ≤ H.val}, Nat.card ↥(H.val.val.map π) = p ^ k := by
    intro H
    let f := π.comp H.val.val.subtype
    have hker : f.ker = Z.subgroupOf H.val.val := by
      ext x
      simp [f, π, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
    have hker_card : Nat.card f.ker = p := by
      rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe H.property).toEquiv, hZ_card]
    have hran : f.range = H.val.val.map π := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have hmul := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_ker, hker_card, hran, H.val.property] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (pow_succ' p k))
  let toQuotPos : {H : S // Z ≤ H.val} → {Q : Subgroup (P ⧸ Z) // Nat.card Q = p ^ k} :=
    fun H ↦ ⟨H.val.val.map π, hmap_card H⟩
  have hinjPos : Function.Injective toQuotPos := by
    intro H₁ H₂ h
    have hmap : H₁.val.val.map π = H₂.val.val.map π := congrArg Subtype.val h
    have hcomap := congrArg (Subgroup.comap π) hmap
    rw [QuotientGroup.comap_map_mk', QuotientGroup.comap_map_mk',
      sup_eq_right.mpr H₁.property, sup_eq_right.mpr H₂.property] at hcomap
    exact Subtype.ext (Subtype.ext hcomap)
  exact Nat.card_le_card_of_injective toQuotPos hinjPos

private lemma natCard_subgroups_not_containing_central_le {p k : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] {Z : Subgroup P} [Z.Normal]
    (hZ_center : Z ≤ Subgroup.center P) (hZ_card : Nat.card Z = p) :
    Nat.card {H : {H : Subgroup P // Nat.card H = p ^ (k + 1)} // ¬ Z ≤ H.val} ≤
      p ^ (k + 1) * Nat.card {Q : Subgroup (P ⧸ Z) // Nat.card Q = p ^ (k + 1)} := by
  have : Finite (Subgroup P) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Finite (Subgroup (P ⧸ Z)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let π := QuotientGroup.mk' Z
  let S := {H : Subgroup P // Nat.card H = p ^ (k + 1)}
  have hinf_bot : ∀ {K : Subgroup P}, ¬ Z ≤ K → K ⊓ Z = ⊥ := by
    intro K hnot
    have hdvd : Nat.card ↥(K ⊓ Z) ∣ p := by
      rw [← hZ_card,
        ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : K ⊓ Z ≤ Z)).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact subgroup_eq_bot_of_natCard_le_one h1.le
    · exfalso
      have heq : K ⊓ Z = Z :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (hZ_card.trans hp_eq.symm).le
      exact hnot (heq ▸ inf_le_left)
  have hmap_card_neg : ∀ H : {H : S // ¬ Z ≤ H.val}, Nat.card ↥(H.val.val.map π) = p ^ (k + 1) := by
    intro H
    have hbot : H.val.val ⊓ Z = ⊥ := hinf_bot H.property
    let f := π.comp H.val.val.subtype
    have hinj_f : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff]
      refine (Subgroup.eq_bot_iff_forall f.ker).mpr fun x hx ↦ Subtype.ext ?_
      have hxZ : (x : P) ∈ Z := by
        simpa [f, π, QuotientGroup.eq_one_iff] using MonoidHom.mem_ker.mp hx
      have hx_bot : (x : P) ∈ (⊥ : Subgroup P) := hbot ▸ ⟨x.property, hxZ⟩
      exact Subgroup.mem_bot.mp hx_bot
    have hran : f.range = H.val.val.map π := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    rw [← hran, ← Nat.card_congr (MulEquiv.ofBijective f.rangeRestrict
      ⟨hinj_f.of_comp (f := Subtype.val), f.rangeRestrict_surjective⟩).toEquiv, H.val.property]
  let QTarget := {Q : Subgroup (P ⧸ Z) // Nat.card Q = p ^ (k + 1)}
  let proj : {H : S // ¬ Z ≤ H.val} → QTarget := fun H ↦ ⟨H.val.val.map π, hmap_card_neg H⟩
  have hfiber_le : ∀ Q : QTarget,
      Nat.card {H : {H : S // ¬ Z ≤ H.val} // proj H = Q} ≤ p ^ (k + 1) := by
    intro Q
    let toStd : {H : {H : S // ¬ Z ≤ H.val} // proj H = Q} →
        {K : Subgroup P // (Nat.card K = p ^ (k + 1) ∧ K ⊓ Z = ⊥) ∧ K.map π = Q.val} :=
      fun H ↦ ⟨H.val.val.val, ⟨H.val.val.property, hinf_bot H.val.property⟩, congrArg Subtype.val
          H.property⟩
    have hinj_std : Function.Injective toStd := fun _ _ h ↦
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun u ↦ u.val) h)))
    exact (Nat.card_le_card_of_injective toStd hinj_std).trans
      (natCard_fiber_not_le_center_le_pow hp hZ_center hZ_card Q.val)
  exact natCard_le_mul_of_fiber_le proj (p ^ (k + 1)) hfiber_le

/-- **Hall–Shalev Gaussian binomial subgroup bound**: for a prime $p$, a finite group $P$ of order
$|P| = p^a$, and any $k \in \mathbb{N}$, the number of subgroups of $P$ of order $p^k$ is at most
$\binom{a}{k}_p$. -/
theorem natCard_subgroup_natCard_eq_le_qBinom {p a : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p ^ a) (k : ℕ) :
    Nat.card {H : Subgroup P // Nat.card H = p ^ k} ≤ qBinom p a k := by
  induction a generalizing P k with
  | zero =>
    have : Finite (Subgroup P) := Finite.of_injective SetLike.coe SetLike.coe_injective
    cases k with
    | zero =>
      rw [qBinom_zero_right]
      exact natCard_subgroup_natCard_eq_one_le_one
    | succ k =>
      rw [qBinom_zero_left_succ]
      have : IsEmpty {H : Subgroup P // Nat.card H = p ^ (k + 1)} :=
        ⟨fun H ↦ by
          have hle : Nat.card H.val ≤ 1 :=
            (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
              (by simpa using hP.le)
          have hgt : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
          exact hgt.not_ge (H.property ▸ hle)⟩
      simp
  | succ a ih =>
    have : Finite (Subgroup P) := Finite.of_injective SetLike.coe SetLike.coe_injective
    cases k with
    | zero =>
      rw [qBinom_zero_right]
      exact natCard_subgroup_natCard_eq_one_le_one
    | succ k =>
      obtain ⟨Z, hZ_center, hZ_norm, hZ_card, hPZ_card⟩ :=
        exists_central_subgroup_natCard_eq_prime hp hP
      let S := {H : Subgroup P // Nat.card H = p ^ (k + 1)}
      classical
      have hsplit : Nat.card S =
          Nat.card {H : S // Z ≤ H.val} + Nat.card {H : S // ¬ Z ≤ H.val} := by
        rw [← Nat.card_sum]
        exact (Nat.card_congr (Equiv.sumCompl (fun H : S ↦ Z ≤ H.val))).symm
      have hpos_le : Nat.card {H : S // Z ≤ H.val} ≤ qBinom p a k :=
        (natCard_subgroups_containing_central_le hp hZ_card).trans (ih hPZ_card k)
      have hneg_le : Nat.card {H : S // ¬ Z ≤ H.val} ≤ p ^ (k + 1) * qBinom p a (k + 1) :=
        (natCard_subgroups_not_containing_central_le hp hZ_center hZ_card).trans
          (Nat.mul_le_mul_left (p ^ (k + 1)) (ih hPZ_card (k + 1)))
      rw [hsplit, qBinom_succ_succ, add_comm (p ^ (k + 1) * _)]
      exact Nat.add_le_add hpos_le hneg_le

/-- For a prime $p$, a finite group $P$ of order $|P| = p^a$, and any $k \in \mathbb{N}$, the
number of subgroups of $P$ of index $[P : H] = p^k$ is at most $\binom{a}{k}_p$. -/
theorem natCard_subgroup_index_eq_le_qBinom {p a : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p ^ a) (k : ℕ) :
    Nat.card {H : Subgroup P // H.index = p ^ k} ≤ qBinom p a k := by
  rcases le_or_gt k a with hka | hlt
  · have hiff : ∀ H : Subgroup P, H.index = p ^ k ↔ Nat.card H = p ^ (a - k) := by
      intro H
      have hmul : Nat.card H * H.index = p ^ (a - k) * p ^ k := by
        rw [H.card_mul_index, hP, ← pow_add, Nat.sub_add_cancel hka]
      refine ⟨fun hi ↦ ?_, fun hc ↦ ?_⟩
      · rw [hi] at hmul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) hmul
      · rw [hc] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (a - k)) hmul
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), ← qBinom_symm p hka]
    exact natCard_subgroup_natCard_eq_le_qBinom hp hP (a - k)
  · rw [qBinom_eq_zero_of_lt p hlt]
    have : IsEmpty {H : Subgroup P // H.index = p ^ k} :=
      ⟨fun H ↦ by
        have hmul := H.val.card_mul_index
        rw [H.property, hP] at hmul
        have hle : p ^ k ≤ p ^ a :=
          hmul ▸ Nat.le_mul_of_pos_left (p ^ k) (Nat.card_pos (α := H.val))
        exact (Nat.pow_lt_pow_right hp.one_lt hlt).not_ge hle⟩
    simp

/-- For a prime $p$ and a finite group $P$ of order $|P| = p^a$, the total number of subgroups of
$P$ is bounded above by the sum of the Gaussian $q$-binomial coefficients
$\sum_{k=0}^a \binom{a}{k}_p$. -/
theorem natCard_subgroup_le_sum_qBinom {p a : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p ^ a) :
    Nat.card (Subgroup P) ≤ ∑ k ∈ Finset.range (a + 1), qBinom p a k := by
  rw [natCard_subgroup_eq_sum_natCard_eq hp hP]
  exact Finset.sum_le_sum fun k _ ↦ natCard_subgroup_natCard_eq_le_qBinom hp hP k

end UpperBounds

end IsPGroup

namespace Subgroup

section ElemAbelianAndStrictness

/-- Exact Gaussian binomial subgroup enumeration on elementary abelian $p$-groups: for a prime $p$
and $a, k \in \mathbb{N}$, the number of subgroups of `Fin a → Multiplicative (ZMod p)` of order
$p^k$ equals $\binom{a}{k}_p$. -/
theorem natCard_elemAbelian_natCard_eq {p : ℕ} [Fact p.Prime] (a k : ℕ) :
    Nat.card {H : Subgroup (Fin a → Multiplicative (ZMod p)) // Nat.card H = p ^ k} =
      qBinom p a k := by
  have hp : p.Prime := Fact.out
  let eMul : Multiplicative (Fin a → ZMod p) ≃* (Fin a → Multiplicative (ZMod p)) :=
    MulEquiv.funMultiplicative (Fin a) (ZMod p)
  let eSub : Submodule (ZMod p) (Fin a → ZMod p) ≃o Subgroup (Fin a → Multiplicative (ZMod p)) :=
    ((AddSubgroup.toZModSubmodule p (M := Fin a → ZMod p)).symm.trans
      AddSubgroup.toSubgroup).trans eMul.mapSubgroup
  have hcard_eq : ∀ W : Submodule (ZMod p) (Fin a → ZMod p),
      Nat.card ↥(eSub W) = p ^ Module.finrank (ZMod p) W := by
    intro W
    let U : AddSubgroup (Fin a → ZMod p) := W.toAddSubgroup
    have h1 : Nat.card ↥(eSub W) = Nat.card ↥(AddSubgroup.toSubgroup U) :=
      (Nat.card_congr (eMul.subgroupMap (AddSubgroup.toSubgroup U)).toEquiv).symm
    have h2 : Nat.card ↥(AddSubgroup.toSubgroup U) = Nat.card ↥W :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨Multiplicative.toAdd x.val, x.property⟩
          invFun := fun y ↦ ⟨Multiplicative.ofAdd y.val, y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, h2, Module.natCard_eq_pow_finrank (K := ZMod p) (V := W), Nat.card_zmod]
  have hpred : ∀ W : Submodule (ZMod p) (Fin a → ZMod p),
      Nat.card ↥(eSub W) = p ^ k ↔ Module.finrank (ZMod p) W = k := fun W ↦ by
    rw [hcard_eq W]
    exact (Nat.pow_right_injective hp.one_lt).eq_iff
  let eSubtype :
      {W : Submodule (ZMod p) (Fin a → ZMod p) // Module.finrank (ZMod p) W = k} ≃
        {H : Subgroup (Fin a → Multiplicative (ZMod p)) // Nat.card H = p ^ k} :=
    (Equiv.subtypeEquivRight fun W ↦ (hpred W).symm).trans
      (eSub.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl)
  rw [← Nat.card_congr eSubtype,
    Submodule.natCard_finrank_eq (F := ZMod p) (V := Fin a → ZMod p) k,
    Nat.card_zmod, Module.finrank_fin_fun]

/-- For a prime $p$ and $a \in \mathbb{N}$, the total number of subgroups of the rank-$a$
elementary abelian $p$-group `Fin a → Multiplicative (ZMod p)` equals
$\sum_{k=0}^a \binom{a}{k}_p$, attaining equality in `IsPGroup.natCard_subgroup_le_sum_qBinom`. -/
theorem natCard_subgroup_elemAbelian {p : ℕ} [Fact p.Prime] (a : ℕ) :
    Nat.card (Subgroup (Fin a → Multiplicative (ZMod p))) =
      ∑ k ∈ Finset.range (a + 1), qBinom p a k := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (Fin a → Multiplicative (ZMod p)) = p ^ a := by
    rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_fin]
  rw [natCard_subgroup_eq_sum_natCard_eq hp hcard]
  exact Finset.sum_congr rfl fun k _ ↦ natCard_elemAbelian_natCard_eq a k

/-- In the cyclic $2$-group `Multiplicative (ZMod 4)` of order $4$, there is a unique subgroup of
order $2$. -/
theorem natCard_subgroup_zmod_four_eq_one :
    Nat.card {H : Subgroup (Multiplicative (ZMod 4)) // Nat.card H = 2 ^ 1} = 1 := by
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  have hg_ord : orderOf g = 2 :=
    orderOf_eq_prime (by decide : g ^ 2 = 1) (by decide : g ≠ 1)
  let H₀ : Subgroup (Multiplicative (ZMod 4)) := Subgroup.zpowers g
  have hH₀_card : Nat.card H₀ = 2 ^ 1 := by
    rw [pow_one, Nat.card_zpowers, hg_ord]
  have huniq : ∀ H : Subgroup (Multiplicative (ZMod 4)), Nat.card H = 2 ^ 1 → H = H₀ := by
    intro H hH
    have hgt : 1 < Nat.card H := by omega
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hgt
    obtain ⟨x, hx_ne⟩ := exists_ne (1 : H)
    have hx_sq : (x : Multiplicative (ZMod 4)) ^ 2 = 1 := by
      have hpow : x ^ Nat.card H = 1 := pow_card_eq_one'
      rw [hH, pow_one] at hpow
      exact congrArg Subtype.val hpow
    have hx_val_ne : (x : Multiplicative (ZMod 4)) ≠ 1 := fun h ↦ hx_ne (Subtype.ext h)
    have honly : ∀ y : Multiplicative (ZMod 4), y ≠ 1 → y ^ 2 = 1 → y = g := by decide
    have hxg : (x : Multiplicative (ZMod 4)) = g := honly x hx_val_ne hx_sq
    have hle : H₀ ≤ H := Subgroup.zpowers_le.mpr (hxg ▸ x.property)
    exact (Subgroup.eq_of_le_of_card_ge hle (hH.trans hH₀_card.symm).le).symm
  have : Unique {H : Subgroup (Multiplicative (ZMod 4)) // Nat.card H = 2 ^ 1} :=
    { default := ⟨H₀, hH₀_card⟩
      uniq := fun H ↦ Subtype.ext (huniq H.val H.property) }
  exact Nat.card_unique

/-- Strict-inequality witness for `IsPGroup.natCard_subgroup_natCard_eq_le_qBinom`: in the cyclic
$2$-group `Multiplicative (ZMod 4)` of order $2^2 = 4$, the number of subgroups of order $2^1 = 2$
is $1$, strictly less than $\binom{2}{1}_2 = 3$. -/
theorem natCard_subgroup_zmod_four_lt_qBinom :
    Nat.card {H : Subgroup (Multiplicative (ZMod 4)) // Nat.card H = 2 ^ 1} < qBinom 2 2 1 := by
  have hq : qBinom 2 2 1 = 3 := by
    rw [qBinom_succ_succ, qBinom_self, qBinom_zero_right]
    decide
  rw [natCard_subgroup_zmod_four_eq_one, hq]
  decide

end ElemAbelianAndStrictness

end Subgroup

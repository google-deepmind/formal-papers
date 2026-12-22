module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import TauCeti.GroupTheory.Nilpotent

/-!
# Normal Subgroup Refinements, Self-Centralizing Maximal Abelian Normal Subgroups, and Class Bounds

In a finite $p$-group $G$ (where $p$ is prime), nilpotency forces every nontrivial normal subgroup
$N \trianglelefteq G$ to meet the center $Z(G)$ nontrivially, and hence to contain a central
normal subgroup of prime order $p$. Passing to quotients refines any normal subgroup interval
$M \le N$ into a chain of normal subgroups whose successive factors have order $p$ and are central
in $G$. This normal refinement mechanism governs three foundational structural theorems on finite
$p$-groups:

1. **Central prime-order subgroups and normal central filtrations**: every nontrivial normal
   subgroup $N \trianglelefteq G$ contains an element of order $p$ in $N \cap Z(G)$ and a normal
   central subgroup of order $p$; every strict normal inclusion $M < N$ admits an intermediate
   normal subgroup $K \trianglelefteq G$ of order $p \cdot |M|$ central modulo $M$
   (`K ≤ Subgroup.upperCentralSeriesStep M`), yielding normal subgroups of every intermediate
   prime-power order and full normal central step-by-$p$ filtrations.
2. **Sharp nilpotency class upper bound**: any group $G$ of prime-power order $|G| = p^n$ with
   $n \ge 2$ is nilpotent of class at most $n - 1$
   (`IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow`).
3. **Burnside–Roquette theorem on maximal normal abelian subgroups**: every maximal normal
   abelian subgroup $A \trianglelefteq G$ of a finite $p$-group is self-centralizing
   ($C_G(A) = A$), so finite $p$-groups always possess self-centralizing normal abelian subgroups,
   and for any normal subgroup $A \trianglelefteq G$ with $C_G(A) = A$ conjugation embeds $G / A$
   into $\mathrm{Aut}(A)$ so that $|G / A| \mid |\mathrm{Aut}(A)|$.
4. **Burnside–Alperin quadratic order bound and large abelian normal subgroups**: refining a
   normal abelian subgroup $A \trianglelefteq G$ of order $p^k$ with $C_G(A) = A$ by a normal
   central filtration $1 = A_0 < A_1 < \dots < A_k = A$ bounds each successive centralizer index
   $[C_G(A_i) : C_G(A_{i+1})]$ by $|A_i| = p^i$ via a crossed commutator homomorphism, proving
   $|G / A| \mid p^{\binom{k}{2}}$, $|G| \mid p^{\binom{k+1}{2}}$, and $2n \le k(k + 1)$ when
   $|G| = p^n$. Consequently every group of order $p^n$ admits a self-centralizing normal abelian
   subgroup of order $p^k$ satisfying $2n \le k(k + 1)$.
5. **Domain-authentic sharpness on $D_8$ (`DihedralGroup 4`)**: in the non-abelian $2$-group
   $D_8$ of order $2^3 = 8$, the cyclic rotation subgroup $C_4$ (`TauCeti.dihedralRotations 4`) of
   order $2^2 = 4$ is self-centralizing and maximal among normal abelian subgroups, attaining
   equality simultaneously in the nilpotency class bound $\mathrm{cl}(D_8) = 2 = 3 - 1$ and in the
   quadratic order bound $|D_8 / C_4| = 2 = 2^{\binom{2}{2}}$, $|D_8| = 8 = 2^{\binom{3}{2}}$, and
   $2 \cdot 3 = 2 \cdot (2 + 1)$.

## Main declarations

- `IsPGroup.exists_mem_inf_center_orderOf_eq_prime`,
  `IsPGroup.exists_le_inf_center_card_eq_prime`: central elements and normal central subgroups of
  order $p$ inside any nontrivial normal subgroup $N$ of a finite $p$-group.
- `Subgroup.le_upperCentralSeriesStep_iff_commutator_top_le`,
  `IsPGroup.exists_normal_step_of_lt`, `IsPGroup.exists_normal_step_commutator_le_of_lt`:
  equivalence between $K \le \mathrm{upperCentralSeriesStep}(M)$ and $\lbrack K, G\rbrack \le M$,
  and normal step refinement $M \le K \le N$ with $|K| = p \cdot |M|$ for $M < N$.
- `IsPGroup.exists_normal_between_card_eq_pow`: existence of a normal subgroup of order $p^k$
  between normal subgroups $M \le N$ of orders $p^a$ and $p^b$ for $a \le k \le b$.
- `IsPGroup.exists_normal_central_filtration_of_card_eq_pow`,
  `IsPGroup.exists_normal_central_commutator_filtration_of_card_eq_pow`: ascending normal central
  filtration $A_0 = \bot \le \dots \le A_k = N$ with $|A_{i+1}| = p \cdot |A_i|$,
  $A_{i+1} \le \mathrm{upperCentralSeriesStep}(A_i)$, and $\lbrack A_{i+1}, G\rbrack \le A_i$.
- `IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow`: sharp upper bound
  $\mathrm{nilpotencyClass}(G) \le n - 1$ for $|G| = p^n$ with $n \ge 2$.
- `IsPGroup.centralizer_eq_self_of_maximal_normal_abelian`,
  `IsPGroup.exists_normal_isMulCommutative_centralizer_eq_self`,
  `Subgroup.quotientConjNormalHom`, `Subgroup.quotientConjNormalHom_def`,
  `Subgroup.quotientConjNormalHom_mk`, `Subgroup.quotientConjNormalHom_injective_iff`,
  `Subgroup.quotientConjNormalHom_injective`,
  `Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self`: Burnside–Roquette
  self-centralization of maximal normal abelian subgroups, canonical conjugation homomorphism
  $G / A \to \mathrm{Aut}(A)$ with injectivity characterization $C_G(A) = A$, and quotient
  divisibility into $\mathrm{Aut}(A)$.
- `IsPGroup.natCard_quotient_dvd_pow_choose_two_of_centralizer_eq_self`,
  `IsPGroup.natCard_dvd_pow_choose_succ_two_of_centralizer_eq_self`,
  `IsPGroup.two_mul_le_mul_succ_of_centralizer_eq_self`,
  `IsPGroup.exists_normal_isMulCommutative_natCard_eq_pow_two_mul_le`: Burnside–Alperin divisibility
  $|G / A| \mid p^{\binom{k}{2}}$, $|G| \mid p^{\binom{k+1}{2}}$, and existence of normal abelian
  subgroups of order $p^k$ with $2n \le k(k + 1)$.
- `IsPGroup.isPGroup_two_dihedralGroup_four`,
  `IsPGroup.natCard_dihedralRotations_four`,
  `IsPGroup.natCard_quotient_dihedralRotations_four`,
  `IsPGroup.centralizer_dihedralRotations_four`,
  `IsPGroup.maximal_normal_abelian_dihedralRotations_four`,
  `IsPGroup.not_isMulCommutative_dihedralGroup_four`,
  `IsPGroup.nilpotencyClass_dihedralGroup_four`: sharpness and non-vacuity witnesses on
  `DihedralGroup 4`.

## References

* Stefanos Aivazidis, Maria Loukaki, *Subgroup congruences for groups of prime power order*,
  arXiv:2201.07504 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Subgroup

section SelfCentralizing

variable {G : Type*} [Group G]

private lemma ker_conjNormal (A : Subgroup G) [A.Normal] :
    (MulAut.conjNormal (H := A)).ker = Subgroup.centralizer (A : Set G) := by
  ext g
  simp [MulEquiv.ext_iff, Subtype.ext_iff, Subgroup.mem_centralizer_iff,
    eq_mul_inv_iff_mul_eq, eq_comm]

/-- For any normal commutative subgroup $A \trianglelefteq G$, conjugation by ambient elements
descends along $G \twoheadrightarrow G / A$ to a canonical group homomorphism
$G / A \to \mathrm{Aut}(A)$. -/
def quotientConjNormalHom (A : Subgroup G) [A.Normal] [IsMulCommutative ↥A] :
    G ⧸ A →* MulAut A :=
  QuotientGroup.lift A (MulAut.conjNormal (H := A)) (fun g hg ↦
    MonoidHom.mem_ker.mpr <| MulEquiv.ext fun a ↦ Subtype.ext <| by
      rw [MulAut.conjNormal_apply, MulAut.one_apply,
        ← Subgroup.le_centralizer A hg a.val a.property,
        mul_inv_cancel_right])

/-- Unfolding equation for `Subgroup.quotientConjNormalHom` as the `QuotientGroup.lift` of
`MulAut.conjNormal`. -/
theorem quotientConjNormalHom_def (A : Subgroup G) [A.Normal] [IsMulCommutative ↥A] :
    quotientConjNormalHom A =
      QuotientGroup.lift A (MulAut.conjNormal (H := A)) (fun g hg ↦
        MonoidHom.mem_ker.mpr <| MulEquiv.ext fun a ↦ Subtype.ext <| by
          rw [MulAut.conjNormal_apply, MulAut.one_apply,
            ← Subgroup.le_centralizer A hg a.val a.property,
            mul_inv_cancel_right]) :=
  (rfl)

/-- On a coset `(g : G ⧸ A)`, `Subgroup.quotientConjNormalHom A` acts as conjugation by `g`
(`MulAut.conjNormal g`). -/
@[simp, grind =]
theorem quotientConjNormalHom_mk (A : Subgroup G) [A.Normal] [IsMulCommutative ↥A] (g : G) :
    quotientConjNormalHom A (g : G ⧸ A) = MulAut.conjNormal g :=
  (rfl)

/-- For a normal commutative subgroup $A \trianglelefteq G$, the induced conjugation homomorphism
$G / A \to \mathrm{Aut}(A)$ is injective if and only if $A$ is self-centralizing
($C_G(A) = A$). -/
theorem quotientConjNormalHom_injective_iff {A : Subgroup G} [A.Normal] [IsMulCommutative ↥A] :
    Function.Injective (quotientConjNormalHom A) ↔ Subgroup.centralizer (A : Set G) = A := by
  rw [quotientConjNormalHom_def, QuotientGroup.injective_lift_iff, ker_conjNormal, eq_comm]

/-- If a normal commutative subgroup $A \trianglelefteq G$ is self-centralizing ($C_G(A) = A$),
then conjugation induces an injective group homomorphism $G / A \hookrightarrow \mathrm{Aut}(A)$. -/
theorem quotientConjNormalHom_injective {A : Subgroup G} [A.Normal] [IsMulCommutative ↥A]
    (hC : Subgroup.centralizer (A : Set G) = A) :
    Function.Injective (quotientConjNormalHom A) :=
  quotientConjNormalHom_injective_iff.mpr hC

/-- If a normal subgroup $A \trianglelefteq G$ equals its own centralizer in $G$, then conjugation
on $A$ induces an injective homomorphism $G / A \hookrightarrow \mathrm{Aut}(A)$, so $|G / A|$
divides $|\mathrm{Aut}(A)|$. Unconditional in $G$: when either side is infinite, `Nat.card` takes
the value $0$ and divisibility continues to hold (`0 ∣ 0`, and if $\mathrm{Aut}(A)$ is finite then
so is $G / A$). -/
theorem natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self
    {A : Subgroup G} [A.Normal] (hC : Subgroup.centralizer (A : Set G) = A) :
    Nat.card (G ⧸ A) ∣ Nat.card (MulAut A) := by
  have hker : (MulAut.conjNormal (H := A)).ker = A := (ker_conjNormal A).trans hC
  let e : G ⧸ A ≃* (MulAut.conjNormal (H := A)).range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange (MulAut.conjNormal (H := A)))
  rw [Nat.card_congr e.toEquiv]
  exact Subgroup.card_subgroup_dvd_card _

/-- For any subgroup $K \le G$ and normal subgroup $M \trianglelefteq G$, containment in
`Subgroup.upperCentralSeriesStep M` is equivalent to the commutator bound
$\lbrack K, G\rbrack \le M$. -/
@[simp]
theorem le_upperCentralSeriesStep_iff_commutator_top_le {M K : Subgroup G} [M.Normal] :
    K ≤ Subgroup.upperCentralSeriesStep M ↔ ⁅K, (⊤ : Subgroup G)⁆ ≤ M := by
  rw [Subgroup.commutator_le]
  exact ⟨fun h k hk g _ ↦ (Subgroup.mem_upperCentralSeriesStep M k).mp (h hk) g,
    fun h k hk ↦
      (Subgroup.mem_upperCentralSeriesStep M k).mpr fun g ↦ h k hk g (Subgroup.mem_top g)⟩

end SelfCentralizing

end Subgroup

namespace IsPGroup

section NormalRefinement

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Every nontrivial normal subgroup $N$ of a finite $p$-group $G$ contains a central element
$z \in N \cap Z(G)$ of prime order $p$. -/
theorem exists_mem_inf_center_orderOf_eq_prime [Finite G] (hG : IsPGroup p G)
    {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) :
    ∃ z ∈ N ⊓ Subgroup.center G, orderOf z = p := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have hne : N ⊓ Subgroup.center G ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hN
  have : Nontrivial ↥(N ⊓ Subgroup.center G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hne
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := ↥(N ⊓ Subgroup.center G)) p
    ((hG.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  exact ⟨z, z.property, (Subgroup.orderOf_coe z).trans hz⟩

/-- Every nontrivial normal subgroup $N$ of a finite $p$-group $G$ contains a normal subgroup
$Z_0 \le N \cap Z(G)$ of prime order $p$. -/
theorem exists_le_inf_center_card_eq_prime [Finite G] (hG : IsPGroup p G)
    {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) :
    ∃ Z₀ : Subgroup G, Z₀ ≤ N ⊓ Subgroup.center G ∧ Z₀.Normal ∧ Nat.card Z₀ = p := by
  obtain ⟨z, hz, hord⟩ := hG.exists_mem_inf_center_orderOf_eq_prime hN
  have hle : Subgroup.zpowers z ≤ N ⊓ Subgroup.center G := Subgroup.zpowers_le.mpr hz
  refine ⟨Subgroup.zpowers z, hle, Subgroup.normal_of_le_center (hle.trans inf_le_right), ?_⟩
  rw [Nat.card_zpowers, hord]

/-- Given normal subgroups $M < N$ of a finite $p$-group $G$, there exists a normal subgroup
$K \trianglelefteq G$ with $M \le K \le N$, $|K| = p \cdot |M|$, and $K / M \le Z(G / M)$
(expressed without quotients as `K ≤ Subgroup.upperCentralSeriesStep M`). -/
theorem exists_normal_step_of_lt [Finite G] (hG : IsPGroup p G)
    {M N : Subgroup G} [M.Normal] [N.Normal] (hMN : M < N) :
    ∃ K : Subgroup G, K.Normal ∧ M ≤ K ∧ K ≤ N ∧ Nat.card K = p * Nat.card M ∧
      K ≤ Subgroup.upperCentralSeriesStep M := by
  let f := QuotientGroup.mk' M
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective M
  have hmap_ne : N.map f ≠ ⊥ := by
    intro hbot
    have hle : N ≤ M := by
      rw [← QuotientGroup.ker_mk' M, ← Subgroup.map_eq_bot_iff]
      exact hbot
    exact hMN.not_ge hle
  obtain ⟨Z₀, hZ₀_le, hZ₀_norm, hZ₀_card⟩ :=
    (hG.to_quotient M).exists_le_inf_center_card_eq_prime hmap_ne
  let K := Z₀.comap f
  have hKM : M ≤ K := QuotientGroup.le_comap_mk' M Z₀
  have hKN : K ≤ N := by
    have hcomap := Subgroup.comap_mono (f := f) (hZ₀_le.trans inf_le_left)
    rwa [QuotientGroup.comap_map_mk', sup_eq_right.mpr hMN.le] at hcomap
  have hKstep : K ≤ Subgroup.upperCentralSeriesStep M := by
    rw [Subgroup.upperCentralSeriesStep_eq_comap_center]
    exact Subgroup.comap_mono (hZ₀_le.trans inf_le_right)
  have hKcard : Nat.card K = p * Nat.card M := by
    have hrel := Subgroup.relIndex_ker f (K := K)
    rw [QuotientGroup.ker_mk', Subgroup.map_comap_eq_self_of_surjective hf, hZ₀_card] at hrel
    have hmul := Subgroup.relIndex_mul_card (H := M) (K := K)
    rw [inf_of_le_left hKM, hrel] at hmul
    exact hmul.symm
  exact ⟨K, inferInstance, hKM, hKN, hKcard, hKstep⟩

/-- Given normal subgroups $M < N$ of a finite $p$-group $G$, there exists a normal subgroup
$K \trianglelefteq G$ with $M \le K \le N$, $|K| = p \cdot |M|$, and $\lbrack K, G\rbrack \le M$. -/
theorem exists_normal_step_commutator_le_of_lt [Finite G] (hG : IsPGroup p G)
    {M N : Subgroup G} [M.Normal] [N.Normal] (hMN : M < N) :
    ∃ K : Subgroup G, K.Normal ∧ M ≤ K ∧ K ≤ N ∧ Nat.card K = p * Nat.card M ∧
      ⁅K, (⊤ : Subgroup G)⁆ ≤ M := by
  obtain ⟨K, hKnorm, hMK, hKN, hKcard, hKstep⟩ := hG.exists_normal_step_of_lt hMN
  exact ⟨K, hKnorm, hMK, hKN, hKcard,
    Subgroup.le_upperCentralSeriesStep_iff_commutator_top_le.mp hKstep⟩

private lemma exists_normal_central_chain_between [Finite G] (hG : IsPGroup p G)
    {M N : Subgroup G} [M.Normal] [N.Normal] (hMN : M ≤ N) {a : ℕ}
    (hM : Nat.card M = p ^ a) :
    ∀ d : ℕ, Nat.card N = p ^ (a + d) →
      ∃ A : ℕ → Subgroup G, A 0 = M ∧ A d = N ∧
        ∃ hAnorm : ∀ i, (A i).Normal,
          ∀ i < d, A i ≤ A (i + 1) ∧ Nat.card (A (i + 1)) = p * Nat.card (A i) ∧
            have := hAnorm i; A (i + 1) ≤ Subgroup.upperCentralSeriesStep (A i) := by
  intro d
  induction d generalizing M a with
  | zero =>
    intro hN
    have hcard_eq : Nat.card M = Nat.card N := by simpa [hM] using hN.symm
    have heq : M = N := Subgroup.eq_of_le_of_card_ge hMN hcard_eq.ge
    refine ⟨fun _ ↦ M, rfl, heq, ⟨fun _ ↦ inferInstance, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩⟩
  | succ d ih =>
    intro hN
    have hlt : M < N := lt_of_le_of_ne hMN fun heq ↦ by
      rw [heq, hN] at hM
      exact (Nat.lt_add_of_pos_right (Nat.succ_pos d)).ne
        (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hM.symm)
    obtain ⟨K, hK_norm, hMK, hKN, hK_card, hK_step⟩ := hG.exists_normal_step_of_lt hlt
    have hK_pow : Nat.card K = p ^ (a + 1) := by rw [hK_card, hM, pow_succ']
    have hN_pow : Nat.card N = p ^ (a + 1 + d) := by
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using hN
    obtain ⟨B, hB0, hBd, hBnorm, hBstep⟩ := @ih K hK_norm hKN (a + 1) hK_pow hN_pow
    let A : ℕ → Subgroup G := Nat.rec M (fun j _ ↦ B j)
    have hAnorm : ∀ i, (A i).Normal := by
      rintro (_ | j)
      · exact ‹M.Normal›
      · exact hBnorm j
    refine ⟨A, rfl, hBd, hAnorm, ?_⟩
    rintro (_ | j) hj
    · refine ⟨?_, ?_, ?_⟩
      · simpa [A, hB0] using hMK
      · simpa [A, hB0] using hK_card
      · simpa [A, hB0] using hK_step
    · exact hBstep j (Nat.lt_of_succ_lt_succ hj)

/-- Between any two nested normal subgroups $M \le N$ of orders $p^a$ and $p^b$ in a finite
$p$-group $G$, there exists a normal subgroup $K \trianglelefteq G$ with $M \le K \le N$ of every
intermediate prime-power order $p^k$ ($a \le k \le b$). -/
theorem exists_normal_between_card_eq_pow [Finite G] (hG : IsPGroup p G)
    {M N : Subgroup G} [M.Normal] [N.Normal] (hMN : M ≤ N) {a b k : ℕ}
    (hM : Nat.card M = p ^ a) (hN : Nat.card N = p ^ b) (hak : a ≤ k) (hkb : k ≤ b) :
    ∃ K : Subgroup G, K.Normal ∧ M ≤ K ∧ K ≤ N ∧ Nat.card K = p ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hak.trans hkb)
  obtain ⟨A, hA0, hAd, hAnorm, hAstep⟩ :=
    exists_normal_central_chain_between hG hMN hM d hN
  have hle_chain : ∀ {u v : ℕ}, u ≤ v → v ≤ d → A u ≤ A v := by
    intro u v huv hvd
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction r with
    | zero => simp
    | succ r ihr =>
      have hur : u + r < d := by omega
      exact (ihr (by omega) (by omega)).trans (hAstep (u + r) hur).1
  have hcard_chain : ∀ j ≤ d, Nat.card (A j) = p ^ (a + j) := by
    intro j hj
    induction j with
    | zero => simp [hA0, hM]
    | succ j ihj =>
      have hjd : j < d := by omega
      rw [(hAstep j hjd).2.1, ihj (by omega), ← pow_succ', Nat.add_assoc]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hak
  have hjd : j ≤ d := by omega
  exact ⟨A j, hAnorm j, hA0 ▸ hle_chain (Nat.zero_le j) hjd, hAd ▸ hle_chain hjd le_rfl,
    hcard_chain j hjd⟩

/-- Every normal subgroup $N \trianglelefteq G$ of order $p^k$ in a finite $p$-group $G$ admits a
normal central filtration $A_0 = \bot \le A_1 \le \dots \le A_k = N$ such that each $A_i$ is normal
in $G$, $|A_{i+1}| = p \cdot |A_i|$, and $A_{i+1} / A_i \le Z(G / A_i)$ for all $i < k$. -/
theorem exists_normal_central_filtration_of_card_eq_pow [Finite G] (hG : IsPGroup p G)
    {N : Subgroup G} [N.Normal] {k : ℕ} (hN : Nat.card N = p ^ k) :
    ∃ A : ℕ → Subgroup G, A 0 = ⊥ ∧ A k = N ∧
      ∃ hA : ∀ i, (A i).Normal,
        ∀ i < k, A i ≤ A (i + 1) ∧ Nat.card (A (i + 1)) = p * Nat.card (A i) ∧
          have := hA i; A (i + 1) ≤ Subgroup.upperCentralSeriesStep (A i) :=
  exists_normal_central_chain_between hG (M := ⊥) bot_le (a := 0) (by simp) k (by simpa using hN)

/-- Every normal subgroup $N \trianglelefteq G$ of order $p^k$ in a finite $p$-group $G$ admits a
normal chain $A_0 = \bot \le A_1 \le \dots \le A_k = N$ such that each $A_i$ is normal in $G$,
$|A_{i+1}| = p \cdot |A_i|$, and $\lbrack A_{i+1}, G\rbrack \le A_i$ for all $i < k$. -/
theorem exists_normal_central_commutator_filtration_of_card_eq_pow [Finite G] (hG : IsPGroup p G)
    {N : Subgroup G} [N.Normal] {k : ℕ} (hN : Nat.card N = p ^ k) :
    ∃ A : ℕ → Subgroup G, A 0 = ⊥ ∧ A k = N ∧ (∀ i, (A i).Normal) ∧
      ∀ i < k, A i ≤ A (i + 1) ∧ Nat.card (A (i + 1)) = p * Nat.card (A i) ∧
        ⁅A (i + 1), (⊤ : Subgroup G)⁆ ≤ A i := by
  obtain ⟨A, hA0, hAk, hAnorm, hAstep⟩ :=
    hG.exists_normal_central_filtration_of_card_eq_pow hN
  refine ⟨A, hA0, hAk, hAnorm, fun i hi ↦ ?_⟩
  have := hAnorm i
  obtain ⟨hle, hcard, hstep⟩ := hAstep i hi
  exact ⟨hle, hcard, Subgroup.le_upperCentralSeriesStep_iff_commutator_top_le.mp hstep⟩

end NormalRefinement

section NilpotencyClassBound

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- A group $G$ of prime-power order $|G| = p^n$ with $n \ge 2$ has nilpotency class at most
$n - 1$. -/
theorem nilpotencyClass_le_pred_of_natCard_eq_pow {n : ℕ} (hn : 2 ≤ n)
    (hcard : Nat.card G = p ^ n) : Group.nilpotencyClass G ≤ n - 1 := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    have hfin : Finite G :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
    have hG : IsPGroup p G := IsPGroup.of_card hcard
    have : Group.IsNilpotent G := hG.isNilpotent
    by_cases hn2 : n = 2
    · subst hn2
      have : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
      simpa using Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr this
    · have hn_gt2 : 2 < n := lt_of_le_of_ne hn (Ne.symm hn2)
      obtain ⟨c, hc_pos, hc⟩ := IsPGroup.card_center_eq_prime_pow hcard (by omega)
      have hq_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
      rw [hcard, hc] at hq_mul
      have hdvd : Nat.card (G ⧸ Subgroup.center G) ∣ p ^ n := ⟨p ^ c, by rw [hq_mul]⟩
      obtain ⟨q, -, hq_card⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      rw [hq_card, ← pow_add] at hq_mul
      have hqc : q + c = n := Nat.pow_right_injective hp.one_lt hq_mul.symm
      have : Nontrivial G := (hG.nontrivial_iff_card).mpr ⟨n, by omega, hcard⟩
      rw [Group.nilpotencyClass_eq_quotient_center_add_one]
      by_cases hq2 : q < 2
      · have hcomm : IsMulCommutative (G ⧸ Subgroup.center G) := by
          interval_cases q
          · have : Subsingleton (G ⧸ Subgroup.center G) :=
              Finite.card_le_one_iff_subsingleton.mp (by simp [hq_card])
            infer_instance
          · have : IsCyclic (G ⧸ Subgroup.center G) :=
              isCyclic_of_prime_card (p := p) (by simpa using hq_card)
            infer_instance
        have hle1 : Group.nilpotencyClass (G ⧸ Subgroup.center G) ≤ 1 :=
          Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr hcomm
        omega
      · push Not at hq2
        have hqn : q < n := by omega
        have hstep := ih q hqn hq2 hq_card
        omega

end NilpotencyClassBound

section MaximalNormalAbelian

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- **Burnside–Roquette theorem**: every maximal normal abelian subgroup $A$ of a finite $p$-group
$G$ is self-centralizing ($C_G(A) = A$). Indeed, if $A < C_G(A)$, normal step refinement produces a
normal subgroup $K \trianglelefteq G$ with $A \le K \le C_G(A)$ and $[K : A] = p$; then $K / A$ is
cyclic while $A \le Z(K)$, forcing $K$ to be abelian and contradicting maximality of $A$. -/
theorem centralizer_eq_self_of_maximal_normal_abelian [Finite G] (hG : IsPGroup p G)
    {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H) A) :
    Subgroup.centralizer (A : Set G) = A := by
  obtain ⟨hAnorm, hAcomm⟩ := hmax.prop
  have hle : A ≤ Subgroup.centralizer (A : Set G) := Subgroup.le_centralizer A
  by_contra hne
  have hlt : A < Subgroup.centralizer (A : Set G) := lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨K, hKnorm, hAK, hKC, hKcard, -⟩ := hG.exists_normal_step_of_lt hlt
  have hKA_card : Nat.card (K ⧸ A.subgroupOf K) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf K)
    rw [hKcard, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAK).toEquiv] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul.symm
  have : IsCyclic (K ⧸ A.subgroupOf K) := isCyclic_of_prime_card hKA_card
  have hle_center : (QuotientGroup.mk' (A.subgroupOf K)).ker ≤ Subgroup.center K := by
    rw [QuotientGroup.ker_mk']
    intro a ha
    rw [Subgroup.mem_center_iff]
    intro k
    ext
    exact (hKC k.property a.val ha).symm
  have hKcomm : IsMulCommutative ↥K :=
    (QuotientGroup.mk' (A.subgroupOf K)).isMulCommutative_of_isCyclic_of_ker_le_center hle_center
  have hKA : K ≤ A := hmax.2 ⟨hKnorm, hKcomm⟩ hAK
  have hcard_le : Nat.card K ≤ Nat.card A := Subgroup.card_le_of_le hKA
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [hKcard] at hcard_le
  exact (lt_mul_of_one_lt_left Nat.card_pos hp).not_ge hcard_le

/-- Every finite $p$-group $G$ possesses a self-centralizing normal abelian subgroup
$A \trianglelefteq G$. -/
theorem exists_normal_isMulCommutative_centralizer_eq_self [Finite G] (hG : IsPGroup p G) :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative ↥A ∧ Subgroup.centralizer (A : Set G) = A := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have hbot : (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H) ⊥ :=
    ⟨inferInstance, inferInstance⟩
  obtain ⟨A, -, hmax⟩ :=
    Finite.exists_le_maximal (p := fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H) hbot
  exact ⟨A, hmax.prop.1, hmax.prop.2, hG.centralizer_eq_self_of_maximal_normal_abelian hmax⟩

end MaximalNormalAbelian

section QuadraticOrderBound

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

open scoped commutatorElement in
/-- Across a normal central step $B_1 \le B_2$ of index $p$ (`|B₂| = p * |B₁|` and
`B₂ ≤ upperCentralSeriesStep B₁`), choosing a coset generator $x$ of $B_2 / B_1$ sends each
$g \in C_G(B_1)$ to the commutator $\lbrack x, g\rbrack \in B_1$; because $C_G(B_1)$ centralizes
$B_1$, this map is a group homomorphism with kernel $C_G(B_2) \cap C_G(B_1) = C_G(B_2)$, so
$[C_G(B_1) : C_G(B_2)] \mid |B_1|$. -/
private lemma relIndex_centralizer_dvd_of_central_step [Finite G]
    {B₁ B₂ : Subgroup G} [B₁.Normal]
    (hB₁₂ : B₁ ≤ B₂) (hcard : Nat.card B₂ = p * Nat.card B₁)
    (hstep : B₂ ≤ Subgroup.upperCentralSeriesStep B₁) :
    (Subgroup.centralizer (B₂ : Set G)).relIndex (Subgroup.centralizer (B₁ : Set G)) ∣
      Nat.card B₁ := by
  let H := Subgroup.centralizer (B₁ : Set G)
  have hQ_card : Nat.card (B₂ ⧸ B₁.subgroupOf B₂) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (B₁.subgroupOf B₂)
    rw [hcard, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB₁₂).toEquiv] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul.symm
  have : IsCyclic (B₂ ⧸ B₁.subgroupOf B₂) := isCyclic_of_prime_card hQ_card
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := B₂ ⧸ B₁.subgroupOf B₂)
  obtain ⟨⟨x, hxB₂⟩, rfl⟩ := QuotientGroup.mk_surjective q
  have hgen : B₂ = B₁ ⊔ Subgroup.zpowers x := by
    refine le_antisymm (fun y hy ↦ ?_) (sup_le hB₁₂ (Subgroup.zpowers_le.mpr hxB₂))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hq (⟨y, hy⟩ : B₂))
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_iff_div_mem] at hn
    have hmem : x ^ n * y⁻¹ ∈ B₁ := by
      simpa [Subgroup.mem_subgroupOf, div_eq_mul_inv] using hn
    have hy_eq : y = (x ^ n * y⁻¹)⁻¹ * x ^ n := by group
    rw [hy_eq]
    exact Subgroup.mul_mem_sup (inv_mem hmem) (Subgroup.zpow_mem_zpowers x n)
  have hmem_cb2 : ∀ g : H, (g : G) ∈ Subgroup.centralizer (B₂ : Set G) ↔ ⁅x, (g : G)⁆ = 1 := by
    intro g
    refine ⟨fun hg ↦ Subgroup.mem_centralizer_iff_commutator_eq_one.mp hg x hxB₂, fun hxg ↦ ?_⟩
    have hle : B₂ ≤ Subgroup.centralizer {(g : G)} := by
      rw [hgen, sup_le_iff, Subgroup.zpowers_le]
      exact ⟨fun b hb ↦ Subgroup.mem_centralizer_singleton_iff.mpr (g.property b hb),
        Subgroup.mem_centralizer_singleton_iff.mpr (commutatorElement_eq_one_iff_mul_comm.mp hxg)⟩
    exact fun y hy ↦ Subgroup.mem_centralizer_singleton_iff.mp (hle hy)
  have hc_mem : ∀ g : H, ⁅x, (g : G)⁆ ∈ B₁ := fun g ↦ hstep hxB₂ (g : G)
  let c : H →* B₁ :=
    { toFun := fun g ↦ ⟨⁅x, (g : G)⁆, hc_mem g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| by
        calc
          ⁅x, (g₁ : G) * (g₂ : G)⁆
            = ⁅x, (g₁ : G)⁆ * ((g₁ : G) * ⁅x, (g₂ : G)⁆ * (g₁ : G)⁻¹) := by
                simp [commutatorElement_def, mul_assoc]
          _ = ⁅x, (g₁ : G)⁆ * ⁅x, (g₂ : G)⁆ := by
                have h2 : (g₁ : G) * ⁅x, (g₂ : G)⁆ * (g₁ : G)⁻¹ = ⁅x, (g₂ : G)⁆ := by
                  rw [← (g₁.property _ (hc_mem g₂)), mul_inv_cancel_right]
                rw [h2] }
  have hker : c.ker = (Subgroup.centralizer (B₂ : Set G)).subgroupOf H := by
    ext g
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one, c, MonoidHom.coe_mk,
      OneHom.coe_mk, Subgroup.mem_subgroupOf, hmem_cb2]
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card c.range

private lemma index_centralizer_dvd_pow_choose_two_of_filtration [Finite G]
    {F : ℕ → Subgroup G} (hF0 : F 0 = ⊥) (hFnorm : ∀ i, (F i).Normal) :
    ∀ m : ℕ,
      (∀ i < m, F i ≤ F (i + 1) ∧ Nat.card (F (i + 1)) = p * Nat.card (F i) ∧
        have := hFnorm i; F (i + 1) ≤ Subgroup.upperCentralSeriesStep (F i)) →
      (Subgroup.centralizer (F m : Set G)).index ∣ p ^ Nat.choose m 2 := by
  intro m
  induction m with
  | zero =>
    intro _
    have htop : Subgroup.centralizer (F 0 : Set G) = ⊤ := by
      rw [hF0]
      simp
    simp [htop]
  | succ m ih =>
    intro hstep
    have ihm := ih (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
    have hcard_F : ∀ j ≤ m, Nat.card (F j) = p ^ j := by
      intro j hj
      induction j with
      | zero => simp [hF0]
      | succ j ihj =>
        have hjm : j < m + 1 := by omega
        rw [(hstep j hjm).2.1, ihj (Nat.le_of_succ_le hj), pow_succ']
    obtain ⟨hFm_le, hFm_card, hFm_step⟩ := hstep m (Nat.lt_succ_self m)
    have hC_le : Subgroup.centralizer (F (m + 1) : Set G) ≤ Subgroup.centralizer (F m : Set G) :=
      Subgroup.centralizer_le hFm_le
    have hrel_dvd :
        (Subgroup.centralizer (F (m + 1) : Set G)).relIndex
          (Subgroup.centralizer (F m : Set G)) ∣ p ^ m := by
      have := hFnorm m
      rw [← hcard_F m le_rfl]
      exact relIndex_centralizer_dvd_of_central_step hFm_le hFm_card hFm_step
    rw [← Subgroup.relIndex_mul_index hC_le, Nat.choose_succ_succ m 1, Nat.choose_one_right,
      pow_add]
    exact mul_dvd_mul hrel_dvd ihm

/-- **Burnside–Alperin quotient bound**: if $A \trianglelefteq G$ is a self-centralizing normal
subgroup of order $p^k$ in a finite $p$-group $G$ (which is necessarily abelian since
$A = C_G(A)$ implies $A \le C_G(A)$, and in particular applies to every maximal normal abelian
subgroup of order $p^k$), then $|G / A|$ divides $p^{\binom{k}{2}}$. -/
theorem natCard_quotient_dvd_pow_choose_two_of_centralizer_eq_self [Finite G] (hG : IsPGroup p G)
    {A : Subgroup G} [A.Normal]
    (hC : Subgroup.centralizer (A : Set G) = A) {k : ℕ} (hA : Nat.card A = p ^ k) :
    Nat.card (G ⧸ A) ∣ p ^ Nat.choose k 2 := by
  obtain ⟨F, hF0, hFk, hFnorm, hFstep⟩ :=
    hG.exists_normal_central_filtration_of_card_eq_pow hA
  have hdvd := index_centralizer_dvd_pow_choose_two_of_filtration hF0 hFnorm k hFstep
  rwa [hFk, hC, Subgroup.index_eq_card] at hdvd

/-- **Burnside–Alperin ambient order bound**: if $A \trianglelefteq G$ is a self-centralizing normal
subgroup of order $p^k$ in a finite $p$-group $G$, then $|G|$ divides
$p^{\binom{k+1}{2}} = p^{k + \binom{k}{2}}$. -/
theorem natCard_dvd_pow_choose_succ_two_of_centralizer_eq_self [Finite G] (hG : IsPGroup p G)
    {A : Subgroup G} [A.Normal]
    (hC : Subgroup.centralizer (A : Set G) = A) {k : ℕ} (hA : Nat.card A = p ^ k) :
    Nat.card G ∣ p ^ Nat.choose (k + 1) 2 := by
  have hquot := hG.natCard_quotient_dvd_pow_choose_two_of_centralizer_eq_self hC hA
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup A, hA, Nat.choose_succ_succ k 1,
    Nat.choose_one_right, add_comm k (Nat.choose k 2), pow_add]
  exact mul_dvd_mul_right hquot (p ^ k)

/-- In a finite $p$-group $G$ of order $p^n$, every self-centralizing normal subgroup
$A \trianglelefteq G$ of order $p^k$ satisfies the quadratic exponent inequality
$2n \le k(k + 1)$. -/
theorem two_mul_le_mul_succ_of_centralizer_eq_self [Finite G] (hG : IsPGroup p G)
    {A : Subgroup G} [A.Normal]
    (hC : Subgroup.centralizer (A : Set G) = A) {k : ℕ} (hA : Nat.card A = p ^ k)
    {n : ℕ} (hGn : Nat.card G = p ^ n) :
    2 * n ≤ k * (k + 1) := by
  have hp : p.Prime := Fact.out
  have hdvd := hG.natCard_dvd_pow_choose_succ_two_of_centralizer_eq_self hC hA
  rw [hGn] at hdvd
  have hle : n ≤ Nat.choose (k + 1) 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hmul : 2 * Nat.choose (k + 1) 2 = k * (k + 1) := by
    rw [Nat.choose_two_right (k + 1), Nat.add_sub_cancel, mul_comm (k + 1) k,
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]
  omega

/-- **Burnside–Alperin large abelian normal subgroup theorem**: every group $G$ of prime-power order
$|G| = p^n$ contains a self-centralizing normal abelian subgroup $A \trianglelefteq G$ of order
$p^k$ satisfying $2n \le k(k + 1)$. -/
theorem exists_normal_isMulCommutative_natCard_eq_pow_two_mul_le {n : ℕ}
    (hGn : Nat.card G = p ^ n) :
    ∃ (A : Subgroup G) (k : ℕ), A.Normal ∧ IsMulCommutative ↥A ∧
      Subgroup.centralizer (A : Set G) = A ∧ Nat.card A = p ^ k ∧ 2 * n ≤ k * (k + 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hGn]; exact pow_ne_zero n hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hGn
  obtain ⟨A, hAnorm, hAcomm, hC⟩ := hG.exists_normal_isMulCommutative_centralizer_eq_self
  obtain ⟨k, hAk⟩ := (hG.to_subgroup A).exists_card_eq
  exact ⟨A, k, hAnorm, hAcomm, hC, hAk,
    hG.two_mul_le_mul_succ_of_centralizer_eq_self hC hAk hGn⟩

end QuadraticOrderBound

section DihedralSharpness

/-- The dihedral group $D_8$ (`DihedralGroup 4`) of order $8 = 2^3$ is a $2$-group. -/
theorem isPGroup_two_dihedralGroup_four : IsPGroup 2 (DihedralGroup 4) :=
  IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)

/-- In $D_8$ (`DihedralGroup 4`), the cyclic rotation subgroup `TauCeti.dihedralRotations 4` has
order $4 = 2^2$ ($p = 2$, $k = 2$). -/
theorem natCard_dihedralRotations_four :
    Nat.card ↥(TauCeti.dihedralRotations 4) = 2 ^ 2 := by
  rw [TauCeti.card_dihedralRotations]
  decide

/-- In $D_8$ (`DihedralGroup 4`), the quotient by `TauCeti.dihedralRotations 4` has order
$2 = 2^{\binom{2}{2}}$, attaining equality in
`IsPGroup.natCard_quotient_dvd_pow_choose_two_of_centralizer_eq_self`. -/
theorem natCard_quotient_dihedralRotations_four :
    Nat.card (DihedralGroup 4 ⧸ TauCeti.dihedralRotations 4) = 2 ^ Nat.choose 2 2 := by
  rw [← Subgroup.index_eq_card, TauCeti.index_dihedralRotations]
  decide

/-- In $D_8$ (`DihedralGroup 4`), the cyclic rotation subgroup `TauCeti.dihedralRotations 4` of
order $4$ is self-centralizing: every reflection inverts the order-$4$ generator `DihedralGroup.r 1`
under conjugation, whereas `r 1 ≠ (r 1)⁻¹` in `ZMod 4`. -/
theorem centralizer_dihedralRotations_four :
    Subgroup.centralizer (TauCeti.dihedralRotations 4 : Set (DihedralGroup 4)) =
      TauCeti.dihedralRotations 4 := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.le_centralizer (TauCeti.dihedralRotations 4))
  by_contra hnot
  have hconj := TauCeti.conj_eq_inv_of_notMem_dihedralRotations hnot
    (TauCeti.r_mem_dihedralRotations (1 : ZMod 4))
  have hcomm := hg (DihedralGroup.r 1) (TauCeti.r_mem_dihedralRotations 1)
  have heq : DihedralGroup.r (1 : ZMod 4) = (DihedralGroup.r 1)⁻¹ := by
    calc
      DihedralGroup.r (1 : ZMod 4) = g * DihedralGroup.r 1 * g⁻¹ := by
        rw [← hcomm, mul_inv_cancel_right]
      _ = (DihedralGroup.r 1)⁻¹ := hconj
  rw [DihedralGroup.inv_r] at heq
  revert heq
  decide

/-- The cyclic rotation subgroup `TauCeti.dihedralRotations 4` of order $4$ is a maximal normal
abelian subgroup of `DihedralGroup 4`, witnessing sharpness of the Burnside–Alperin bound at
$p = 2$, $n = 3$, $k = 2$ ($2 \cdot 3 = 2 \cdot (2 + 1)$). -/
theorem maximal_normal_abelian_dihedralRotations_four :
    Maximal (fun H : Subgroup (DihedralGroup 4) ↦ H.Normal ∧ IsMulCommutative ↥H)
      (TauCeti.dihedralRotations 4) := by
  refine ⟨⟨inferInstance, inferInstance⟩, fun H ⟨_, _⟩ hle ↦ ?_⟩
  calc
    H ≤ Subgroup.centralizer (H : Set (DihedralGroup 4)) := Subgroup.le_centralizer H
    _ ≤ Subgroup.centralizer (TauCeti.dihedralRotations 4 : Set (DihedralGroup 4)) :=
      Subgroup.centralizer_le hle
    _ = TauCeti.dihedralRotations 4 := centralizer_dihedralRotations_four

/-- The dihedral group `DihedralGroup 4` of order $8$ is non-abelian. -/
theorem not_isMulCommutative_dihedralGroup_four : ¬ IsMulCommutative (DihedralGroup 4) := by
  intro hcomm
  have htop_le : (⊤ : Subgroup (DihedralGroup 4)) ≤ TauCeti.dihedralRotations 4 :=
    maximal_normal_abelian_dihedralRotations_four.2 ⟨inferInstance, inferInstance⟩ le_top
  exact TauCeti.sr_notMem_dihedralRotations (0 : ZMod 4) (htop_le (Subgroup.mem_top _))

/-- The dihedral group `DihedralGroup 4` of order $2^3 = 8$ has nilpotency class $2 = 3 - 1$,
attaining equality in `IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow`. -/
theorem nilpotencyClass_dihedralGroup_four : Group.nilpotencyClass (DihedralGroup 4) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 (DihedralGroup 4) := isPGroup_two_dihedralGroup_four
  have : Group.IsNilpotent (DihedralGroup 4) := hG.isNilpotent
  have hle : Group.nilpotencyClass (DihedralGroup 4) ≤ 2 :=
    nilpotencyClass_le_pred_of_natCard_eq_pow (p := 2) (n := 3) (by decide)
      (by rw [DihedralGroup.nat_card]; decide)
  have hnot1 : ¬ Group.nilpotencyClass (DihedralGroup 4) ≤ 1 := by
    rw [Group.IsNilpotent.nilpotencyClass_le_one_iff]
    exact not_isMulCommutative_dihedralGroup_four
  omega

end DihedralSharpness

end IsPGroup

end

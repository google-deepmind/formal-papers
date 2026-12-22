module

public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Hall's Identity and the Cohen--Lenstra Probability Distribution

Unconditional proof under standard Lean axioms of Philip Hall's identity
$$\sum_{[A]} \frac{1}{|\mathrm{Aut}(A)|} = \prod_{k = 1}^{\infty} (1 - p^{-k})^{-1}$$
summing over all isomorphism classes of finite abelian $p$-groups for a prime $p$, together with
the resulting normalization $\sum_{[A]} w_p(A) = 1$ of the Cohen--Lenstra weights and the canonical
Cohen--Lenstra probability mass function `cohenLenstraPMF`.

The proof counts finite-index subgroups $K \le \mathbb{Z}^N$ of index $p^n$:
1. Splitting $\mathbb{Z}^{N+1} \simeq \mathbb{Z} \times \mathbb{Z}^N$ yields the exact recursion
   $c(N + 1, n) = \sum_{a = 0}^{n} p^{n - a}\,c(N, n - a)$, whose Cauchy-product generating series
   evaluates to $\sum_{n = 0}^\infty c(N, n)\,p^{-Nn} = \prod_{k = 1}^N (1 - p^{-k})^{-1}$.
2. Grouping subgroups $K$ of index $p^n$ by the isomorphism class of $\mathbb{Z}^N / K$ identifies
   each fiber with the quotient of $\mathrm{Surj}(\mathbb{Z}^N, A)$ by the free action of
   $\mathrm{Aut}(A)$, giving $\sum_{[A]} (|\mathrm{Surj}(\mathbb{Z}^N, A)| / |A|^N)\,
   |\mathrm{Aut}(A)|^{-1} = \prod_{k = 1}^N (1 - p^{-k})^{-1}$.
3. For every finite abelian $p$-group $A$, a union bound over proper subgroups shows
   $|\mathrm{Surj}(\mathbb{Z}^N, A)| / |A|^N \to 1$ as $N \to \infty$. Passing to the limit via
   dominated convergence against the summable majorant $|\mathrm{Aut}(A)|^{-1}$ yields Hall's
   identity.

## Main declarations

* **Subgroup recursion and finite Euler product**:
  `PaperLib.NumberTheory.CohenLenstra.finite_addSubgroup_index_eq`,
  `PaperLib.NumberTheory.CohenLenstra.natCard_addSubgroup_index_zero_one`,
  `PaperLib.NumberTheory.CohenLenstra.natCard_addSubgroup_index_zero_of_one_lt`,
  `PaperLib.NumberTheory.CohenLenstra.natCard_addSubgroup_index_succ`,
  `PaperLib.NumberTheory.CohenLenstra.hasSum_natCard_addSubgroup_index_pow`.
* **Surjection counting and asymptotic density $1$**:
  `PaperLib.NumberTheory.CohenLenstra.natCard_quotientEquiv_mul_addAut`,
  `PaperLib.NumberTheory.CohenLenstra.natCard_surjective_hom_le`,
  `PaperLib.NumberTheory.CohenLenstra.tendsto_natCard_surjective_hom_div_pow`.
* **Hall's identity and normalization**:
  `PaperLib.NumberTheory.CohenLenstra.hasSum_inv_natCard_addAut`,
  `PaperLib.NumberTheory.CohenLenstra.tsum_inv_natCard_addAut`,
  `PaperLib.NumberTheory.CohenLenstra.hasSum_cohenLenstraWeight_one`,
  `PaperLib.NumberTheory.CohenLenstra.tsum_cohenLenstraWeight`.
* **Canonical Cohen--Lenstra probability distribution**:
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraPMF`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraPMF_apply`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraPMF_toReal`,
  `PaperLib.NumberTheory.CohenLenstra.cohenLenstraPMF_pos`,
  `PaperLib.NumberTheory.CohenLenstra.support_cohenLenstraPMF`,
  `PaperLib.NumberTheory.CohenLenstra.summable_cohenLenstraPMF_toReal_rpow`.

## References

* P. Hall, *A partition formula connected with Abelian groups*, Comment. Math. Helv. 11 (1938),
  126--129, DOI: 10.1007/BF01199694.
* H. Cohen and H. W. Lenstra Jr., *Heuristics on class groups of number fields*, Number Theory,
  Noordwijkerhout 1983, Lecture Notes in Math. 1068, Springer, 1984, pp. 33--62,
  DOI: 10.1007/BFb0099440.
* Alex Bartel, Adam Morgan, *On the notion of reasonable functions in Cohen--Lenstra type
  heuristics*, arXiv:2610.29880 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.NumberTheory.CohenLenstra

open PaperLib.AddCommGroup Filter
open scoped Topology ENNReal NNReal

/-! ### 1. Counting subgroups of $\mathbb{Z}^N$ of prime-power index -/

section SubgroupCount

/-- Subgroups of $\mathbb{Z}^N$ of index $m$. -/
private abbrev IndexSubgroups (N m : ℕ) : Type :=
  {K : AddSubgroup (Fin N → ℤ) // K.index = m}

/-- Homomorphisms $(\mathrm{Fin}\,N \to \mathbb{Z}) \to_+ A$ correspond bijectively to tuples
$\mathrm{Fin}\,N \to A$ by evaluation on the standard basis vectors. -/
private def freeIntHomEquiv (N : ℕ) (A : Type*) [AddCommGroup A] :
    ((Fin N → ℤ) →+ A) ≃ (Fin N → A) where
  toFun φ i := φ (Pi.single i 1)
  invFun v :=
    { toFun := fun x ↦ ∑ i : Fin N, x i • v i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_zsmul, Finset.sum_add_distrib] }
  left_inv φ := AddMonoidHom.ext fun x ↦ by
    have hx : x = ∑ i : Fin N, x i • Pi.single i (1 : ℤ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    change ∑ i : Fin N, x i • φ (Pi.single i 1) =
      φ (∑ i : Fin N, x i • Pi.single i (1 : ℤ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (map_zsmul φ (x i) (Pi.single i (1 : ℤ))).symm
  right_inv v := by
    funext i
    simp [Pi.single_apply]

/-- Surjective homomorphisms $(\mathrm{Fin}\,N \to \mathbb{Z}) \to_+ A$. -/
private abbrev SurjFromFree (N : ℕ) (A : Type*) [AddCommGroup A] : Type _ :=
  {φ : (Fin N → ℤ) →+ A // Function.Surjective φ}

private lemma finite_freeIntHom (N : ℕ) (A : Type*) [AddCommGroup A] [Finite A] :
    Finite ((Fin N → ℤ) →+ A) :=
  Finite.of_equiv (Fin N → A) (freeIntHomEquiv N A).symm

/-- Every subgroup $K \le \mathbb{Z}^N$ of positive index $m$ contains $m \cdot \mathbb{Z}^N$,
so there are only finitely many subgroups of $\mathbb{Z}^N$ of index $m$. -/
theorem finite_addSubgroup_index_eq (N : ℕ) {m : ℕ} (hm : 0 < m) :
    Finite {K : AddSubgroup (Fin N → ℤ) // K.index = m} := by
  have : NeZero m := ⟨hm.ne'⟩
  let q : (Fin N → ℤ) →+ (Fin N → ZMod m) :=
    { toFun := fun x i ↦ (x i : ZMod m)
      map_zero' := by funext i; simp
      map_add' := fun x y ↦ by funext i; simp }
  have hker_le : ∀ K : IndexSubgroups N m, q.ker ≤ K.val := by
    intro ⟨K, hK⟩ x hx
    have hdiv : ∀ i, (m : ℤ) ∣ x i := by
      intro i
      have hi : (x i : ZMod m) = 0 := congr_fun hx i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mp hi
    choose y hy using hdiv
    have hxy : x = m • y := by
      funext i; simp [hy i, mul_comm]
    rw [hxy]
    have hcard : Nat.card ((Fin N → ℤ) ⧸ K) = m := hK
    have hzero : QuotientAddGroup.mk' K (m • y) = 0 := by
      rw [map_nsmul, ← hcard]
      exact card_nsmul_eq_zero'
    exact (QuotientAddGroup.eq_zero_iff _).mp hzero
  let toSub : IndexSubgroups N m → AddSubgroup (Fin N → ZMod m) :=
    fun K ↦ K.val.map q
  have hinj : Function.Injective toSub := by
    intro K₁ K₂ h
    apply Subtype.ext
    have hcomap : ∀ H : AddSubgroup (Fin N → ℤ), q.ker ≤ H → (H.map q).comap q = H := by
      intro H hle
      ext x
      simp only [AddSubgroup.mem_comap, AddSubgroup.mem_map]
      refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rintro ⟨y, hy, hyx⟩
      have hsub : x - y ∈ q.ker := by
        change q (x - y) = 0
        rw [map_sub, hyx, sub_self]
      have := H.add_mem (hle hsub) hy
      simpa using this
    change K₁.val.map q = K₂.val.map q at h
    rw [← hcomap K₁.val (hker_le K₁), ← hcomap K₂.val (hker_le K₂), h]
  exact Finite.of_injective toSub hinj

/-- The trivial group $\mathbb{Z}^0$ has a unique subgroup of index $1$. -/
theorem natCard_addSubgroup_index_zero_one :
    Nat.card {K : AddSubgroup (Fin 0 → ℤ) // K.index = 1} = 1 := by
  have : Subsingleton (Fin 0 → ℤ) := inferInstance
  have : Unique (IndexSubgroups 0 1) :=
    { default := ⟨⊤, AddSubgroup.index_top⟩
      uniq := fun ⟨K, _⟩ ↦ Subtype.ext (Subsingleton.elim K ⊤) }
  exact Nat.card_unique

/-- The trivial group $\mathbb{Z}^0$ has no subgroup of index $m > 1$. -/
theorem natCard_addSubgroup_index_zero_of_one_lt {m : ℕ} (hm : 1 < m) :
    Nat.card {K : AddSubgroup (Fin 0 → ℤ) // K.index = m} = 0 := by
  have : Subsingleton (Fin 0 → ℤ) := inferInstance
  have : IsEmpty (IndexSubgroups 0 m) :=
    ⟨fun ⟨K, hK⟩ ↦ by
      have htop : K = ⊤ := Subsingleton.elim K ⊤
      rw [htop, AddSubgroup.index_top] at hK
      omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty (IndexSubgroups 0 m)›)

/-- Every subgroup of $\mathbb{Z}$ equals $d \cdot \mathbb{Z}$ where $d$ is its index. -/
private lemma int_addSubgroup_eq_zmultiples_index (I : AddSubgroup ℤ) :
    I = AddSubgroup.zmultiples (I.index : ℤ) := by
  have hcyc : IsAddCyclic I := AddSubgroup.isAddCyclic I
  obtain ⟨⟨k, hkI⟩, hkgen⟩ := hcyc.exists_generator
  have h1 : I = AddSubgroup.zmultiples k := by
    ext x
    simp only [AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := hkgen ⟨x, hx⟩
      exact ⟨n, congr_arg Subtype.val hn⟩
    · rintro ⟨n, rfl⟩
      exact I.zsmul_mem hkI n
  have h2 : I = AddSubgroup.zmultiples (k.natAbs : ℤ) := by
    rw [h1]
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h]
    · conv_lhs => rw [h]
      exact AddSubgroup.zmultiples_neg
  have hidx : (AddSubgroup.zmultiples (k.natAbs : ℤ)).index = k.natAbs :=
    (Int.index_zmultiples (k.natAbs : ℤ)).trans (Int.natAbs_natCast k.natAbs)
  rw [← h2] at hidx
  rwa [← hidx] at h2

/-- Subgroup of $\mathbb{Z} \times G$ generated by $(d, w)$ and $\{0\} \times K'$. -/
private def mkSplitSubgroup {G : Type*} [AddCommGroup G] (d : ℕ) (K' : AddSubgroup G) (w : G) :
    AddSubgroup (ℤ × G) where
  carrier := {z | ∃ q : ℤ, z.1 = q * (d : ℤ) ∧ z.2 - q • w ∈ K'}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨q₁, hq₁, hy₁⟩ ⟨q₂, hq₂, hy₂⟩
    dsimp only at hq₁ hy₁ hq₂ hy₂
    refine ⟨q₁ + q₂, ?_, ?_⟩
    · change x₁ + x₂ = (q₁ + q₂) * (d : ℤ)
      rw [hq₁, hq₂, add_mul]
    · change (y₁ + y₂) - (q₁ + q₂) • w ∈ K'
      have heq : (y₁ + y₂) - (q₁ + q₂) • w = (y₁ - q₁ • w) + (y₂ - q₂ • w) := by
        rw [add_zsmul]; abel
      rw [heq]
      exact K'.add_mem hy₁ hy₂
  neg_mem' := by
    rintro ⟨x, y⟩ ⟨q, hq, hy⟩
    dsimp only at hq hy
    refine ⟨-q, ?_, ?_⟩
    · change -x = (-q) * (d : ℤ)
      rw [hq, neg_mul]
    · change -y - (-q) • w ∈ K'
      have heq : -y - (-q) • w = -(y - q • w) := by rw [neg_zsmul]; abel
      rw [heq]
      exact K'.neg_mem hy

private lemma mkSplitSubgroup_wd {G : Type*} [AddCommGroup G] (d : ℕ) (K' : AddSubgroup G)
    {w₁ w₂ : G} (hw : (QuotientAddGroup.leftRel K') w₁ w₂) :
    mkSplitSubgroup d K' w₁ = mkSplitSubgroup d K' w₂ := by
  have hdiff : w₁ - w₂ ∈ K' := by
    have hmem : -w₁ + w₂ ∈ K' := QuotientAddGroup.leftRel_apply.mp hw
    have hneg := K'.neg_mem hmem
    simpa [sub_eq_add_neg, add_comm] using hneg
  ext ⟨x, y⟩
  simp only [mkSplitSubgroup, AddSubgroup.mem_mk]
  constructor
  · rintro ⟨q, hq, hy⟩
    refine ⟨q, hq, ?_⟩
    have heq : y - q • w₂ = (y - q • w₁) + q • (w₁ - w₂) := by rw [zsmul_sub]; abel
    rw [heq]
    exact K'.add_mem hy (K'.zsmul_mem hdiff q)
  · rintro ⟨q, hq, hy⟩
    refine ⟨q, hq, ?_⟩
    have heq : y - q • w₁ = (y - q • w₂) - q • (w₁ - w₂) := by rw [zsmul_sub]; abel
    rw [heq]
    exact K'.sub_mem hy (K'.zsmul_mem hdiff q)

private lemma mkSplitSubgroup_comap {G : Type*} [AddCommGroup G] (d : ℕ) (K' : AddSubgroup G)
    (w : G) (hd : 0 < d) :
    (mkSplitSubgroup d K' w).comap (AddMonoidHom.inr ℤ G) = K' := by
  have hd0 : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext g
  simp only [AddSubgroup.mem_comap, AddMonoidHom.inr_apply, mkSplitSubgroup, AddSubgroup.mem_mk]
  constructor
  · rintro ⟨q, hq, hg⟩
    have hq0 : q = 0 := (mul_eq_zero.mp hq.symm).resolve_right hd0
    subst hq0; simpa using hg
  · intro hg
    exact ⟨0, by simp, by simpa using hg⟩

private lemma mkSplitSubgroup_map {G : Type*} [AddCommGroup G] (d : ℕ) (K' : AddSubgroup G)
    (w : G) :
    (mkSplitSubgroup d K' w).map (AddMonoidHom.fst ℤ G) = AddSubgroup.zmultiples (d : ℤ) := by
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.coe_fst, mkSplitSubgroup, AddSubgroup.mem_mk,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨⟨x', y⟩, ⟨q, hq, _⟩, rfl⟩
    exact ⟨q, hq.symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨(q * d, q • w), ⟨q, rfl, by simp⟩, rfl⟩

/-- Index multiplicativity for any subgroup $K \le \mathbb{Z} \times G$:
$[ \mathbb{Z} \times G : K ] = [ \mathbb{Z} : \pi_1(K) ] \cdot [ G : K \cap (\{0\} \times G) ]$. -/
private lemma index_prod_int {G : Type*} [AddCommGroup G] (K : AddSubgroup (ℤ × G)) :
    K.index = (K.map (AddMonoidHom.fst ℤ G)).index * (K.comap (AddMonoidHom.inr ℤ G)).index := by
  let inr : G →+ ℤ × G := AddMonoidHom.inr ℤ G
  let fst : ℤ × G →+ ℤ := AddMonoidHom.fst ℤ G
  let K' := K.comap inr
  let I := K.map fst
  let ι : G ⧸ K' →+ (ℤ × G) ⧸ K :=
    QuotientAddGroup.lift K' ((QuotientAddGroup.mk' K).comp inr) fun g hg ↦ by
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      exact hg
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk' K (inr g) = 0 at hq
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hq
    exact (QuotientAddGroup.eq_zero_iff g).mpr hq
  let π : (ℤ × G) ⧸ K →+ ℤ ⧸ I :=
    QuotientAddGroup.lift K ((QuotientAddGroup.mk' I).comp fst) fun z hz ↦ by
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      exact ⟨z, hz, rfl⟩
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk (x, 0), rfl⟩
  have hrange_eq_ker : ι.range = π.ker := by
    ext q
    obtain ⟨⟨x, y⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨q', hq'⟩
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q'
      rw [← hq']
      change QuotientAddGroup.mk' I 0 = 0
      exact map_zero _
    · intro hπ
      change QuotientAddGroup.mk' I x = 0 at hπ
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hπ
      obtain ⟨⟨x', y'⟩, hmem, hx'⟩ := hπ
      change x' = x at hx'
      subst hx'
      refine ⟨QuotientAddGroup.mk (y - y'), ?_⟩
      change QuotientAddGroup.mk ((0 : ℤ), y - y') = QuotientAddGroup.mk (x', y)
      rw [QuotientAddGroup.eq]
      have heq : -((0 : ℤ), y - y') + (x', y) = (x', y') := by
        ext <;> dsimp <;> abel
      rw [heq]
      exact hmem
  have hcard_ker : Nat.card π.ker = Nat.card (G ⧸ K') := by
    rw [← hrange_eq_ker]
    exact (Nat.card_congr (Equiv.ofInjective ι hι_inj)).symm
  have hcard_quot : Nat.card (((ℤ × G) ⧸ K) ⧸ π.ker) = Nat.card (ℤ ⧸ I) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv
  change Nat.card ((ℤ × G) ⧸ K) = Nat.card (ℤ ⧸ I) * Nat.card (G ⧸ K')
  rw [← hcard_quot, ← hcard_ker]
  exact π.ker.index_mul_card.symm

/-- Exact splitting bijection between subgroups $K \le \mathbb{Z} \times G$ of index $p^n$ and
triples $(a, K', \bar{w})$ with $0 \le a \le n$, $K' \le G$ of index $p^{n - a}$, and
$\bar{w} \in G / K'$. -/
private noncomputable def prodIntSubgroupEquiv {p : ℕ} (hp : p.Prime) (G : Type*)
    [AddCommGroup G] (n : ℕ) :
    {K : AddSubgroup (ℤ × G) // K.index = p ^ n} ≃
      Σ a : Fin (n + 1), Σ K' : {H : AddSubgroup G // H.index = p ^ (n - a.val)}, (G ⧸ K'.val) := by
  let inr : G →+ ℤ × G := AddMonoidHom.inr ℤ G
  let fst : ℤ × G →+ ℤ := AddMonoidHom.fst ℤ G
  let bwd (t : Σ a : Fin (n + 1),
      Σ K' : {H : AddSubgroup G // H.index = p ^ (n - a.val)}, (G ⧸ K'.val)) :
      {K : AddSubgroup (ℤ × G) // K.index = p ^ n} :=
    ⟨Quotient.liftOn' t.2.2 (fun w ↦ mkSplitSubgroup (p ^ t.1.val) t.2.1.val w)
        (fun _ _ hw ↦ mkSplitSubgroup_wd (p ^ t.1.val) t.2.1.val hw), by
      obtain ⟨a, ⟨K', hK'⟩, q⟩ := t
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
      dsimp only
      change (mkSplitSubgroup (p ^ a.val) K' w).index = p ^ n
      rw [index_prod_int, mkSplitSubgroup_map, mkSplitSubgroup_comap _ _ _ (pow_pos hp.pos a.val),
        hK', Int.index_zmultiples, Int.natAbs_natCast, ← pow_add,
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.isLt)]⟩
  have hbwd_inj : Function.Injective bwd := by
    rintro ⟨a₁, ⟨K₁, hK₁⟩, q₁⟩ ⟨a₂, ⟨K₂, hK₂⟩, q₂⟩ h
    obtain ⟨w₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨w₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    have hsub : mkSplitSubgroup (p ^ a₁.val) K₁ w₁ = mkSplitSubgroup (p ^ a₂.val) K₂ w₂ :=
      congr_arg Subtype.val h
    have ha_eq : a₁ = a₂ := by
      have hmap := congr_arg (fun L : AddSubgroup (ℤ × G) ↦ (L.map fst).index) hsub
      simp only [fst, mkSplitSubgroup_map, Int.index_zmultiples, Int.natAbs_natCast] at hmap
      exact Fin.ext (Nat.pow_right_injective hp.two_le hmap)
    subst ha_eq
    have hK_eq : K₁ = K₂ := by
      have hcomap := congr_arg (fun L : AddSubgroup (ℤ × G) ↦ L.comap inr) hsub
      simp only [inr, mkSplitSubgroup_comap _ _ _ (pow_pos hp.pos a₁.val)] at hcomap
      exact hcomap
    subst hK_eq
    congr 2
    have hmem : (((p ^ a₁.val : ℕ) : ℤ), w₁) ∈ mkSplitSubgroup (p ^ a₁.val) K₁ w₂ := by
      rw [← hsub]
      exact ⟨1, by simp, by simp⟩
    obtain ⟨q, hq, hy⟩ := hmem
    dsimp only at hq hy
    have hd0 : ((p ^ a₁.val : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos a₁.val).ne'
    have hq1 : q = 1 := mul_right_cancel₀ hd0 (by linarith)
    subst hq1
    rw [one_zsmul] at hy
    rw [QuotientAddGroup.eq]
    have hneg := K₁.neg_mem hy
    simpa [sub_eq_add_neg, add_comm] using hneg
  have hbwd_surj : Function.Surjective bwd := by
    rintro ⟨K, hK⟩
    have hprod : (K.map fst).index * (K.comap inr).index = p ^ n :=
      (index_prod_int K).symm.trans hK
    have hdvd : (K.map fst).index ∣ p ^ n := ⟨(K.comap inr).index, hprod.symm⟩
    obtain ⟨a, ha_le, ha_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hK'_idx : (K.comap inr).index = p ^ (n - a) := by
      rw [ha_eq] at hprod
      have hpow : p ^ a * (K.comap inr).index = p ^ a * p ^ (n - a) := by
        rw [hprod, ← pow_add, Nat.add_sub_of_le ha_le]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) hpow
    have hI : K.map fst = AddSubgroup.zmultiples ((p ^ a : ℕ) : ℤ) := by
      rw [← ha_eq]
      exact int_addSubgroup_eq_zmultiples_index (K.map fst)
    have hmem_fst : ((p ^ a : ℕ) : ℤ) ∈ K.map fst := by
      rw [hI]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨⟨x, w⟩, hw, hx⟩ := hmem_fst
    change x = (p ^ a : ℕ) at hx
    subst hx
    refine ⟨⟨⟨a, Nat.lt_succ_of_le ha_le⟩, ⟨⟨K.comap inr, hK'_idx⟩, QuotientAddGroup.mk w⟩⟩, ?_⟩
    apply Subtype.ext
    change mkSplitSubgroup (p ^ a) (K.comap inr) w = K
    ext ⟨x', y'⟩
    simp only [mkSplitSubgroup, AddSubgroup.mem_mk, AddSubgroup.mem_comap, inr,
      AddMonoidHom.inr_apply]
    constructor
    · rintro ⟨q, rfl, hy⟩
      have hqw : q • (((p ^ a : ℕ) : ℤ), w) ∈ K := K.zsmul_mem hw q
      have hsum := K.add_mem hqw hy
      convert hsum using 1
      ext <;> simp
    · intro hxy
      have hxfst : x' ∈ K.map fst := ⟨(x', y'), hxy, rfl⟩
      rw [hI, AddSubgroup.mem_zmultiples_iff] at hxfst
      obtain ⟨q, hq⟩ := hxfst
      refine ⟨q, by simpa [zsmul_eq_mul] using hq.symm, ?_⟩
      have hqw : q • (((p ^ a : ℕ) : ℤ), w) ∈ K := K.zsmul_mem hw q
      have hdiff := K.sub_mem hxy hqw
      convert hdiff using 1
      ext
      · change (0 : ℤ) = x' - q * ((p ^ a : ℕ) : ℤ)
        rw [← hq, zsmul_eq_mul, Int.cast_id, sub_self]
      · rfl
  exact (Equiv.ofBijective bwd ⟨hbwd_inj, hbwd_surj⟩).symm

/-- An additive isomorphism preserves subgroup indices via `AddSubgroup.map`. -/
private lemma index_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (K : AddSubgroup G) : (K.map e.toAddMonoidHom).index = K.index := by
  let q : (G ⧸ K) ≃+ (H ⧸ K.map e.toAddMonoidHom) :=
    { toFun := QuotientAddGroup.lift K ((QuotientAddGroup.mk' _).comp e.toAddMonoidHom)
        fun g hg ↦ by
          simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          exact ⟨g, hg, rfl⟩
      invFun := QuotientAddGroup.lift (K.map e.toAddMonoidHom)
        ((QuotientAddGroup.mk' K).comp e.symm.toAddMonoidHom) fun h hh ↦ by
          simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          rcases hh with ⟨g, hg, rfl⟩
          simpa using hg
      left_inv := fun x ↦ by
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
        change QuotientAddGroup.mk (e.symm (e g)) = QuotientAddGroup.mk g
        simp
      right_inv := fun y ↦ by
        obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective y
        change QuotientAddGroup.mk (e (e.symm h)) = QuotientAddGroup.mk h
        simp
      map_add' := map_add _ }
  exact (Nat.card_congr q.toEquiv).symm

/-- Exact recursion for the number of index-$p^n$ subgroups of $\mathbb{Z}^{N+1}$ when $p$ is
prime: $c(N + 1, p^n) = \sum_{a = 0}^n p^{n - a}\,c(N, p^{n - a})$. -/
theorem natCard_addSubgroup_index_succ {p : ℕ} (hp : p.Prime) (N n : ℕ) :
    Nat.card {K : AddSubgroup (Fin (N + 1) → ℤ) // K.index = p ^ n} =
      ∑ a ∈ Finset.range (n + 1),
        p ^ (n - a) * Nat.card {K : AddSubgroup (Fin N → ℤ) // K.index = p ^ (n - a)} := by
  let splitFree : (Fin (N + 1) → ℤ) ≃+ ℤ × (Fin N → ℤ) :=
    { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
      invFun := fun ⟨z, y⟩ i ↦ Fin.cases z y i
      left_inv := fun x ↦ by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      right_inv := fun ⟨z, y⟩ ↦ by ext <;> rfl
      map_add' := fun _ _ ↦ rfl }
  let subEqv : IndexSubgroups (N + 1) (p ^ n) ≃
      {K : AddSubgroup (ℤ × (Fin N → ℤ)) // K.index = p ^ n} :=
    { toFun := fun ⟨K, hK⟩ ↦
        ⟨K.map splitFree.toAddMonoidHom, (index_map_addEquiv splitFree K).trans hK⟩
      invFun := fun ⟨L, hL⟩ ↦
        ⟨L.map splitFree.symm.toAddMonoidHom, (index_map_addEquiv splitFree.symm L).trans hL⟩
      left_inv := fun ⟨K, _⟩ ↦ Subtype.ext <| by
        ext x
        simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
        exact ⟨fun ⟨_, ⟨x', hx', h1⟩, h2⟩ ↦ by
          have : x' = x := by rw [← h2, ← h1, splitFree.symm_apply_apply]
          rwa [← this], fun hx ↦ ⟨splitFree x, ⟨x, hx, rfl⟩, splitFree.symm_apply_apply x⟩⟩
      right_inv := fun ⟨L, _⟩ ↦ Subtype.ext <| by
        ext y
        simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
        exact ⟨fun ⟨_, ⟨y', hy', h1⟩, h2⟩ ↦ by
          have : y' = y := by rw [← h2, ← h1, splitFree.apply_symm_apply]
          rwa [← this], fun hy ↦ ⟨splitFree.symm y, ⟨y, hy, rfl⟩, splitFree.apply_symm_apply y⟩⟩ }
  have : ∀ a : Fin (n + 1), Finite (IndexSubgroups N (p ^ (n - a.val))) :=
    fun a ↦ finite_addSubgroup_index_eq N (pow_pos hp.pos _)
  have : ∀ (a : Fin (n + 1)) (K' : IndexSubgroups N (p ^ (n - a.val))),
      Finite ((Fin N → ℤ) ⧸ K'.val) := fun a K' ↦
    Nat.finite_of_card_ne_zero
      (by rw [show Nat.card ((Fin N → ℤ) ⧸ K'.val) = K'.val.index from rfl, K'.property]
          exact (pow_pos hp.pos _).ne')
  rw [Nat.card_congr (subEqv.trans (prodIntSubgroupEquiv hp (Fin N → ℤ) n)),
    Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun a ↦
      Nat.card (Σ K' : IndexSubgroups N (p ^ (n - a)), (Fin N → ℤ) ⧸ K'.val))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have : Finite (IndexSubgroups N (p ^ (n - a))) :=
    finite_addSubgroup_index_eq N (pow_pos hp.pos _)
  let _ := Fintype.ofFinite (IndexSubgroups N (p ^ (n - a)))
  have : ∀ K' : IndexSubgroups N (p ^ (n - a)), Finite ((Fin N → ℤ) ⧸ K'.val) :=
    fun K' ↦ Nat.finite_of_card_ne_zero
      (by rw [show Nat.card ((Fin N → ℤ) ⧸ K'.val) = K'.val.index from rfl, K'.property]
          exact (pow_pos hp.pos _).ne')
  rw [Nat.card_sigma]
  have hconst : ∀ K' : IndexSubgroups N (p ^ (n - a)),
      Nat.card ((Fin N → ℤ) ⧸ K'.val) = p ^ (n - a) := fun K' ↦ K'.property
  simp_rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_univ,
    ← Nat.card_eq_fintype_card]

/-- Finite-rank Euler product generating function for subgroups of $\mathbb{Z}^N$ of prime-power
index when $p$ is prime:
$\sum_{n = 0}^\infty c(N, p^n)\,p^{-Nn} = \prod_{k = 0}^{N - 1} (1 - p^{-(k+1)})^{-1}$. -/
theorem hasSum_natCard_addSubgroup_index_pow {p : ℕ} (hp : p.Prime) (N : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (Nat.card {K : AddSubgroup (Fin N → ℤ) // K.index = p ^ n} : ℝ) *
          (((p : ℝ) ^ N)⁻¹) ^ n)
      (∏ k ∈ Finset.range N, (1 - ((p : ℝ) ^ (k + 1))⁻¹)⁻¹) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, inv_one, one_pow, mul_one]
    have h0 : (Nat.card (IndexSubgroups 0 (p ^ 0)) : ℝ) = 1 := by
      rw [pow_zero, natCard_addSubgroup_index_zero_one, Nat.cast_one]
    rw [← h0]
    exact hasSum_single (0 : ℕ) fun n hn ↦ by
      have hgt : 1 < p ^ n := Nat.one_lt_pow hn hp.one_lt
      rw [natCard_addSubgroup_index_zero_of_one_lt hgt, Nat.cast_zero]
  | succ N ih =>
    let f : ℕ → ℝ := fun a ↦ (((p : ℝ) ^ (N + 1))⁻¹) ^ a
    let g : ℕ → ℝ := fun b ↦ (Nat.card (IndexSubgroups N (p ^ b)) : ℝ) * (((p : ℝ) ^ N)⁻¹) ^ b
    have hr_lt : ((p : ℝ) ^ (N + 1))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (Nat.succ_ne_zero N))
    have hf_sum : HasSum f (1 - ((p : ℝ) ^ (N + 1))⁻¹)⁻¹ :=
      hasSum_geometric_of_lt_one (by positivity) hr_lt
    have hf_norm : Summable (fun a ↦ ‖f a‖) := by
      refine hf_sum.summable.congr fun a ↦ ?_
      exact (Real.norm_of_nonneg (by positivity)).symm
    have hg_norm : Summable (fun b ↦ ‖g b‖) := by
      refine ih.summable.congr fun b ↦ ?_
      exact (Real.norm_of_nonneg (by positivity)).symm
    have hterm : ∀ n : ℕ,
        (Nat.card (IndexSubgroups (N + 1) (p ^ n)) : ℝ) * (((p : ℝ) ^ (N + 1))⁻¹) ^ n =
          ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
      intro n
      rw [natCard_addSubgroup_index_succ hp N n, Nat.cast_sum, Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b ↦ f a * g b]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp only [f, g, Nat.cast_mul, Nat.cast_pow]
      have hsplit : (((p : ℝ) ^ (N + 1))⁻¹) ^ n =
          (((p : ℝ) ^ (N + 1))⁻¹) ^ a * (((p : ℝ) ^ (N + 1))⁻¹) ^ (n - a) := by
        rw [← pow_add, Nat.add_sub_of_le ha_le]
      have hcancel : (p : ℝ) ^ (n - a) * (((p : ℝ) ^ (N + 1))⁻¹) ^ (n - a) =
          (((p : ℝ) ^ N)⁻¹) ^ (n - a) := by
        rw [← mul_pow]
        congr 1
        rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      rw [hsplit]
      calc (p : ℝ) ^ (n - a) * (Nat.card (IndexSubgroups N (p ^ (n - a))) : ℝ) *
            ((((p : ℝ) ^ (N + 1))⁻¹) ^ a * (((p : ℝ) ^ (N + 1))⁻¹) ^ (n - a))
          = (((p : ℝ) ^ (N + 1))⁻¹) ^ a *
            ((Nat.card (IndexSubgroups N (p ^ (n - a))) : ℝ) *
              ((p : ℝ) ^ (n - a) * (((p : ℝ) ^ (N + 1))⁻¹) ^ (n - a))) := by ring
        _ = (((p : ℝ) ^ (N + 1))⁻¹) ^ a *
            ((Nat.card (IndexSubgroups N (p ^ (n - a))) : ℝ) * (((p : ℝ) ^ N)⁻¹) ^ (n - a)) := by
            rw [hcancel]
    have hcauchy_summable :
        Summable (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm).of_norm
    have hcauchy_eq :
        (∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) =
          (∏ k ∈ Finset.range (N + 1), (1 - ((p : ℝ) ^ (k + 1))⁻¹)⁻¹) := by
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm,
        hf_sum.tsum_eq, ih.tsum_eq, Finset.prod_range_succ, mul_comm]
    have hfinal := hcauchy_summable.hasSum
    rw [hcauchy_eq] at hfinal
    exact hfinal.congr_fun hterm

/-! ### 2. Surjection counting and asymptotic density $1$ -/

/-- For any additive abelian group $A$, the number of subgroups $K \le \mathbb{Z}^N$ with
quotient $\mathbb{Z}^N / K \simeq_+ A$, multiplied by $|\mathrm{Aut}(A)|$, equals the number of
surjective homomorphisms $\mathbb{Z}^N \to_+ A$. -/
theorem natCard_quotientEquiv_mul_addAut (N : ℕ) (A : Type*) [AddCommGroup A] :
    Nat.card {K : AddSubgroup (Fin N → ℤ) // Nonempty (((Fin N → ℤ) ⧸ K) ≃+ A)} *
      Nat.card (A ≃+ A) =
      Nat.card {φ : (Fin N → ℤ) →+ A // Function.Surjective φ} := by
  let Fiber := {K : AddSubgroup (Fin N → ℤ) // Nonempty (((Fin N → ℤ) ⧸ K) ≃+ A)}
  let refEquiv (K : Fiber) : ((Fin N → ℤ) ⧸ K.val) ≃+ A := K.property.some
  let refSurj (K : Fiber) : SurjFromFree N A :=
    ⟨(refEquiv K).toAddMonoidHom.comp (QuotientAddGroup.mk' K.val),
      (refEquiv K).surjective.comp (QuotientAddGroup.mk'_surjective K.val)⟩
  have href_ker (K : Fiber) : (refSurj K).val.ker = K.val := by
    ext x
    simp [refSurj]
  let fwd : Fiber × (A ≃+ A) → SurjFromFree N A := fun ⟨K, α⟩ ↦
    ⟨α.toAddMonoidHom.comp (refSurj K).val, α.surjective.comp (refSurj K).property⟩
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨⟨K₁, hK₁⟩, α₁⟩ ⟨⟨K₂, hK₂⟩, α₂⟩ h
    have hfun : ∀ x, α₁ ((refSurj ⟨K₁, hK₁⟩).val x) = α₂ ((refSurj ⟨K₂, hK₂⟩).val x) :=
      fun x ↦ congr_fun (congr_arg (fun ψ : SurjFromFree N A ↦ ⇑ψ.val) h) x
    have hK_eq : K₁ = K₂ := by
      have hk1 : (refSurj ⟨K₁, hK₁⟩).val.ker = K₁ := href_ker ⟨K₁, hK₁⟩
      have hk2 : (refSurj ⟨K₂, hK₂⟩).val.ker = K₂ := href_ker ⟨K₂, hK₂⟩
      rw [← hk1, ← hk2]
      ext x
      simp only [AddMonoidHom.mem_ker]
      constructor
      · intro hx
        have := hfun x
        rw [hx, map_zero] at this
        exact (map_eq_zero_iff α₂ α₂.injective).mp this.symm
      · intro hx
        have := hfun x
        rw [hx, map_zero] at this
        exact (map_eq_zero_iff α₁ α₁.injective).mp this
    subst hK_eq
    refine Prod.ext rfl (AddEquiv.ext fun a ↦ ?_)
    obtain ⟨x, rfl⟩ := (refSurj ⟨K₁, hK₁⟩).property a
    exact hfun x
  have hfwd_surj : Function.Surjective fwd := by
    intro φ
    let K : Fiber := ⟨φ.val.ker, ⟨QuotientAddGroup.quotientKerEquivOfSurjective φ.val φ.property⟩⟩
    let α : A ≃+ A := (refEquiv K).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ.val φ.property)
    refine ⟨(K, α), Subtype.ext (AddMonoidHom.ext fun x ↦ ?_)⟩
    change (QuotientAddGroup.quotientKerEquivOfSurjective φ.val φ.property)
      ((refEquiv K).symm ((refEquiv K) (QuotientAddGroup.mk x))) = φ.val x
    rw [(refEquiv K).symm_apply_apply]
    rfl
  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩)]

/-- Grouping subgroups of $\mathbb{Z}^N$ of index $p^n$ by the partition type of their quotient. -/
private lemma natCard_indexSubgroups_eq_sum_partition {p : ℕ} (hp : p.Prime) (N n : ℕ) :
    (Nat.card (IndexSubgroups N (p ^ n)) : ℝ) =
      ∑ lam : n.Partition,
        (Nat.card (SurjFromFree N (partitionAbelianPGroup p lam)) : ℝ) *
          (Nat.card (partitionAbelianPGroup p lam ≃+ partitionAbelianPGroup p lam) : ℝ)⁻¹ := by
  classical
  have : Finite (IndexSubgroups N (p ^ n)) := finite_addSubgroup_index_eq N (pow_pos hp.pos n)
  have hquot_fin (K : IndexSubgroups N (p ^ n)) : Finite ((Fin N → ℤ) ⧸ K.val) :=
    Nat.finite_of_card_ne_zero
      (by rw [show Nat.card ((Fin N → ℤ) ⧸ K.val) = K.val.index from rfl, K.property]
          exact (pow_pos hp.pos n).ne')
  have hquot_lam (K : IndexSubgroups N (p ^ n)) :
      ∃! lam : n.Partition,
        Nonempty (((Fin N → ℤ) ⧸ K.val) ≃+ partitionAbelianPGroup p lam) := by
    have := hquot_fin K
    have hP : IsAddPGroup p ((Fin N → ℤ) ⧸ K.val) := IsAddPGroup.of_card K.property
    obtain ⟨⟨m, mu⟩, hmu, huniq⟩ :=
      existsUnique_partition_nonempty_addEquiv hp ((Fin N → ℤ) ⧸ K.val) hP
    have hmn : m = n := by
      obtain ⟨e⟩ := hmu
      have hcard : p ^ n = p ^ m := by
        rw [← K.property, show K.val.index = Nat.card ((Fin N → ℤ) ⧸ K.val) from rfl,
          Nat.card_congr e.toEquiv, natCard_partitionAbelianPGroup hp mu]
      exact (Nat.pow_right_injective hp.two_le hcard).symm
    subst hmn
    refine ⟨mu, hmu, fun lam hlam ↦ ?_⟩
    exact eq_of_heq (Sigma.mk.inj (huniq ⟨m, lam⟩ hlam)).2
  let classify (K : IndexSubgroups N (p ^ n)) : n.Partition := (hquot_lam K).choose
  have hclassify_iff (K : IndexSubgroups N (p ^ n)) (lam : n.Partition) :
      classify K = lam ↔
        Nonempty (((Fin N → ℤ) ⧸ K.val) ≃+ partitionAbelianPGroup p lam) :=
    ⟨fun h ↦ h ▸ (hquot_lam K).choose_spec.1,
     fun h ↦ ((hquot_lam K).choose_spec.2 lam h).symm⟩
  have hpart : Nat.card (IndexSubgroups N (p ^ n)) =
      ∑ lam : n.Partition, Nat.card {K : IndexSubgroups N (p ^ n) // classify K = lam} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv classify).symm
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have : ∀ i : Fin (lam.parts.sort (· ≥ ·)).length,
      NeZero (p ^ ((lam.parts.sort (· ≥ ·)).get i)) :=
    fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  let fibEqv : {K : IndexSubgroups N (p ^ n) // classify K = lam} ≃
      {K : AddSubgroup (Fin N → ℤ) //
        Nonempty (((Fin N → ℤ) ⧸ K) ≃+ partitionAbelianPGroup p lam)} :=
    { toFun := fun ⟨K, hK⟩ ↦ ⟨K.val, (hclassify_iff K lam).mp hK⟩
      invFun := fun ⟨K, hK⟩ ↦
        have hidx : K.index = p ^ n := by
          obtain ⟨e⟩ := hK
          exact (Nat.card_congr e.toEquiv).trans (natCard_partitionAbelianPGroup hp lam)
        ⟨⟨K, hidx⟩, (hclassify_iff ⟨K, hidx⟩ lam).mpr hK⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hmul := natCard_quotientEquiv_mul_addAut N (partitionAbelianPGroup p lam)
  have haut_ne : (Nat.card (partitionAbelianPGroup p lam ≃+ partitionAbelianPGroup p lam) : ℝ) ≠
      0 := Nat.cast_ne_zero.mpr (natCard_addAut_pos _).ne'
  rw [Nat.card_congr fibEqv]
  apply mul_right_cancel₀ haut_ne
  rw [mul_assoc, inv_mul_cancel₀ haut_ne, mul_one]
  exact_mod_cast hmul

/-- Stage-$N$ Hall identity over any complete system of finite abelian $p$-group representatives:
$\sum_{x \in X} (|\mathrm{Surj}(\mathbb{Z}^N, G_x)| / |G_x|^N)\,|\mathrm{Aut}(G_x)|^{-1} =
\prod_{k = 0}^{N - 1} (1 - p^{-(k+1)})^{-1}$. -/
private lemma hasSum_surj_density_mul_inv_addAut {p : ℕ} (hp : p.Prime) {X : Type*}
    {G : X → Type u} [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) (N : ℕ) :
    HasSum (fun x : X ↦
        (Nat.card (SurjFromFree N (G x)) : ℝ) /
          ((Nat.card (G x) : ℝ) ^ N) * (Nat.card (G x ≃+ G x) : ℝ)⁻¹)
      (∏ k ∈ Finset.range N, (1 - ((p : ℝ) ^ (k + 1))⁻¹)⁻¹) := by
  let f : X → ℝ := fun x ↦
    (Nat.card (SurjFromFree N (G x)) : ℝ) /
      ((Nat.card (G x) : ℝ) ^ N) * (Nat.card (G x ≃+ G x) : ℝ)⁻¹
  let e := equivSigmaPartition hp hG
  rw [← e.symm.hasSum_iff]
  change HasSum (fun w : Σ n : ℕ, n.Partition ↦ f (e.symm w)) _
  have hf_nn : ∀ s : Σ n : ℕ, n.Partition, 0 ≤ f (e.symm s) := fun s ↦ by
    dsimp only [f]; positivity
  have hfib : ∀ n : ℕ,
      HasSum (fun lam : n.Partition ↦ f (e.symm ⟨n, lam⟩))
        ((Nat.card (IndexSubgroups N (p ^ n)) : ℝ) * (((p : ℝ) ^ N)⁻¹) ^ n) := by
    intro n
    have hsum_eq : (∑ lam : n.Partition, f (e.symm ⟨n, lam⟩)) =
        (Nat.card (IndexSubgroups N (p ^ n)) : ℝ) * (((p : ℝ) ^ N)⁻¹) ^ n := by
      rw [natCard_indexSubgroups_eq_sum_partition hp N n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      dsimp only [f]
      have : Finite (G (e.symm ⟨n, lam⟩)) := hG.finite (e.symm ⟨n, lam⟩)
      have hgx : Nonempty (G (e.symm ⟨n, lam⟩) ≃+ partitionAbelianPGroup p lam) := by
        have h := nonempty_addEquiv_equivSigmaPartition hp hG (e.symm ⟨n, lam⟩)
        have he : e (e.symm ⟨n, lam⟩) = ⟨n, lam⟩ := e.apply_symm_apply ⟨n, lam⟩
        change Nonempty (G (e.symm ⟨n, lam⟩) ≃+ partitionAbelianPGroup p (e (e.symm ⟨n, lam⟩)).2)
          at h
        rwa [he] at h
      obtain ⟨iso⟩ := hgx
      have hsurj : Nat.card (SurjFromFree N (G (e.symm ⟨n, lam⟩))) =
          Nat.card (SurjFromFree N (partitionAbelianPGroup p lam)) :=
        Nat.card_congr
          { toFun := fun φ ↦ ⟨iso.toAddMonoidHom.comp φ.val, iso.surjective.comp φ.property⟩
            invFun := fun ψ ↦ ⟨iso.symm.toAddMonoidHom.comp ψ.val, iso.symm.surjective.comp
                ψ.property⟩
            left_inv := fun φ ↦ Subtype.ext (AddMonoidHom.ext fun x ↦ by simp)
            right_inv := fun ψ ↦ Subtype.ext (AddMonoidHom.ext fun x ↦ by simp) }
      have haut : Nat.card (G (e.symm ⟨n, lam⟩) ≃+ G (e.symm ⟨n, lam⟩)) =
          Nat.card (partitionAbelianPGroup p lam ≃+ partitionAbelianPGroup p lam) :=
        Nat.card_congr
          { toFun := fun α ↦ iso.symm.trans (α.trans iso)
            invFun := fun β ↦ iso.trans (β.trans iso.symm)
            left_inv := fun α ↦ AddEquiv.ext fun x ↦ by simp
            right_inv := fun β ↦ AddEquiv.ext fun y ↦ by simp }
      have hcard : Nat.card (G (e.symm ⟨n, lam⟩)) = p ^ n :=
        (Nat.card_congr iso.toEquiv).trans (natCard_partitionAbelianPGroup hp lam)
      have hpow : (((p : ℝ) ^ n) ^ N)⁻¹ = (((p : ℝ) ^ N)⁻¹) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul, inv_pow]
      rw [hsurj, haut, hcard, Nat.cast_pow, div_eq_mul_inv, hpow]
      ring
    rw [← hsum_eq]
    exact hasSum_fintype (fun lam : n.Partition ↦ f (e.symm ⟨n, lam⟩))
  exact HasSum.sigma_of_hasSum (hasSum_natCard_addSubgroup_index_pow hp N) hfib
    ((summable_sigma_of_nonneg hf_nn).mpr
      ⟨fun n ↦ (hfib n).summable,
        (hasSum_natCard_addSubgroup_index_pow hp N).summable.congr fun n ↦
          ((hfib n).tsum_eq).symm⟩)

/-- For any finite additive abelian group $A$, the number of surjective homomorphisms
$\mathbb{Z}^N \to_+ A$ is at most $|A|^N$. -/
theorem natCard_surjective_hom_le (N : ℕ) (A : Type*) [AddCommGroup A] [Finite A] :
    Nat.card {φ : (Fin N → ℤ) →+ A // Function.Surjective φ} ≤ (Nat.card A) ^ N := by
  have := finite_freeIntHom N A
  have hle : Nat.card (SurjFromFree N A) ≤ Nat.card ((Fin N → ℤ) →+ A) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hhom : Nat.card ((Fin N → ℤ) →+ A) = (Nat.card A) ^ N := by
    rw [Nat.card_congr (freeIntHomEquiv N A), Nat.card_pi]
    simp
  exact hhom ▸ hle

/-- Asymptotic surjection density $1$: for any finite additive abelian group $A$,
$|\mathrm{Surj}(\mathbb{Z}^N, A)| / |A|^N \to 1$ as $N \to \infty$. -/
theorem tendsto_natCard_surjective_hom_div_pow (A : Type*) [AddCommGroup A] [Finite A] :
    Tendsto
      (fun N : ℕ ↦
        (Nat.card {φ : (Fin N → ℤ) →+ A // Function.Surjective φ} : ℝ) /
          ((Nat.card A : ℝ) ^ N))
      atTop (𝓝 1) := by
  classical
  let _ := Fintype.ofFinite A
  have hcard_pos : (0 : ℝ) < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let ProperSub := {H : AddSubgroup A // H ≠ ⊤}
  have hcompl_le (N : ℕ) :
      (Nat.card A) ^ N - Nat.card (SurjFromFree N A) ≤
        ∑ H : ProperSub, (Nat.card H.val) ^ N := by
    have := finite_freeIntHom N A
    let _ := Fintype.ofFinite ((Fin N → ℤ) →+ A)
    let NonSurj := {φ : (Fin N → ℤ) →+ A // ¬ Function.Surjective φ}
    have htotal : Nat.card (SurjFromFree N A) + Nat.card NonSurj = (Nat.card A) ^ N := by
      have hhom : Nat.card ((Fin N → ℤ) →+ A) = (Nat.card A) ^ N := by
        rw [Nat.card_congr (freeIntHomEquiv N A), Nat.card_pi]
        simp
      have hpart : Fintype.card (SurjFromFree N A) + Fintype.card NonSurj =
          Fintype.card ((Fin N → ℤ) →+ A) := by
        have := Fintype.card_subtype_compl (fun φ : (Fin N → ℤ) →+ A ↦ Function.Surjective φ)
        have := Fintype.card_subtype_le (fun φ : (Fin N → ℤ) →+ A ↦ Function.Surjective φ)
        dsimp only [SurjFromFree, NonSurj]; omega
      rw [← hhom, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact hpart
    rw [show (Nat.card A) ^ N - Nat.card (SurjFromFree N A) = Nat.card NonSurj by omega]
    let toSigma : NonSurj → Σ H : ProperSub, (Fin N → H.val) := fun ⟨φ, hφ⟩ ↦
      have hne : φ.range ≠ ⊤ := fun htop ↦
        hφ fun a ↦ AddMonoidHom.mem_range.mp (htop ▸ AddSubgroup.mem_top a)
      ⟨⟨φ.range, hne⟩, fun i ↦ ⟨φ (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩⟩
    have hinj : Function.Injective toSigma := by
      rintro ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ h
      refine Subtype.ext ((freeIntHomEquiv N A).injective (funext fun i ↦ ?_))
      have hval : ∀ (H₁ H₂ : ProperSub) (v₁ : Fin N → H₁.val) (v₂ : Fin N → H₂.val),
          (⟨H₁, v₁⟩ : Σ H : ProperSub, (Fin N → H.val)) = ⟨H₂, v₂⟩ →
            (v₁ i : A) = (v₂ i : A) := by
        rintro H₁ H₂ v₁ v₂ heq
        cases heq
        rfl
      exact hval _ _ _ _ h
    calc Nat.card NonSurj
        ≤ Nat.card (Σ H : ProperSub, (Fin N → H.val)) :=
          Nat.card_le_card_of_injective toSigma hinj
      _ = ∑ H : ProperSub, (Nat.card H.val) ^ N := by
          rw [Nat.card_sigma]
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          rw [Nat.card_pi]; simp
  have hproper_ratio (H : ProperSub) : (Nat.card H.val : ℝ) / (Nat.card A : ℝ) ≤ 1 / 2 := by
    have hidx : 2 ≤ H.val.index := by
      have hne1 : H.val.index ≠ 1 := fun h1 ↦ H.property (AddSubgroup.index_eq_one.mp h1)
      have hpos : 0 < H.val.index := AddSubgroup.index_pos (H := H.val)
      omega
    have hmul : 2 * Nat.card H.val ≤ Nat.card A := by
      calc 2 * Nat.card H.val ≤ H.val.index * Nat.card H.val := Nat.mul_le_mul_right _ hidx
        _ = Nat.card A := H.val.index_mul_card
    have hreal : 2 * (Nat.card H.val : ℝ) ≤ (Nat.card A : ℝ) := by exact_mod_cast hmul
    rw [div_le_iff₀ hcard_pos]
    linarith
  have hsub_tendsto :
      Tendsto (fun N : ℕ ↦ 1 - (Nat.card (SurjFromFree N A) : ℝ) / ((Nat.card A : ℝ) ^ N))
        atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_)
      (f := fun N : ℕ ↦ 1 - (Nat.card (SurjFromFree N A) : ℝ) / ((Nat.card A : ℝ) ^ N))
      (g := fun N : ℕ ↦ (Fintype.card ProperSub : ℝ) * ((1 / 2 : ℝ) ^ N)) ?_
    · have hle : (Nat.card (SurjFromFree N A) : ℝ) ≤ ((Nat.card A : ℝ) ^ N) := by
        exact_mod_cast natCard_surjective_hom_le N A
      have hdiv : (Nat.card (SurjFromFree N A) : ℝ) / ((Nat.card A : ℝ) ^ N) ≤ 1 :=
        (div_le_one (pow_pos hcard_pos N)).mpr hle
      linarith
    · have hpow_pos : (0 : ℝ) < (Nat.card A : ℝ) ^ N := pow_pos hcard_pos N
      have h1 : 1 - (Nat.card (SurjFromFree N A) : ℝ) / ((Nat.card A : ℝ) ^ N) =
          (((Nat.card A) ^ N - Nat.card (SurjFromFree N A) : ℕ) : ℝ) / ((Nat.card A : ℝ) ^ N) := by
        rw [Nat.cast_sub (natCard_surjective_hom_le N A), Nat.cast_pow, sub_div,
          div_self hpow_pos.ne']
      rw [h1, div_le_iff₀ hpow_pos]
      have hc : (((Nat.card A) ^ N - Nat.card (SurjFromFree N A) : ℕ) : ℝ) ≤
          ∑ H : ProperSub, ((Nat.card H.val : ℝ) ^ N) := by
        exact_mod_cast hcompl_le N
      calc (((Nat.card A) ^ N - Nat.card (SurjFromFree N A) : ℕ) : ℝ)
          ≤ ∑ H : ProperSub, ((Nat.card H.val : ℝ) ^ N) := hc
        _ ≤ ∑ _H : ProperSub, ((1 / 2 : ℝ) ^ N * (Nat.card A : ℝ) ^ N) := by
            refine Finset.sum_le_sum fun H _ ↦ ?_
            have hr := hproper_ratio H
            rw [div_le_iff₀ hcard_pos] at hr
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hr N
        _ = (Fintype.card ProperSub : ℝ) * ((1 / 2 : ℝ) ^ N) * (Nat.card A : ℝ) ^ N := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
          (Fintype.card ProperSub : ℝ)
  have := hsub_tendsto.const_sub 1
  simpa only [sub_sub_cancel, sub_zero] using this

end SubgroupCount

/-! ### 3. Hall's identity and normalization of Cohen--Lenstra weights -/

/-- **Hall's identity for finite abelian $p$-groups**: for every prime $p$ and every complete
system of finite abelian $p$-group representatives `G : X → Type u`,
$$\sum_{x \in X} \frac{1}{|\mathrm{Aut}(G_x)|} = \eta_\infty(p)^{-1} =
  \prod_{k = 1}^{\infty} (1 - p^{-k})^{-1}.$$ -/
theorem hasSum_inv_natCard_addAut {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) :
    HasSum (fun x : X ↦ (Nat.card (G x ≃+ G x) : ℝ)⁻¹) (cohenLenstraConst p)⁻¹ := by
  have hbound_sum : Summable (fun x : X ↦ (Nat.card (G x ≃+ G x) : ℝ)⁻¹) := by
    simpa only [Real.rpow_one] using summable_inv_natCard_addAut_rpow hp hG zero_lt_one
  let f : ℕ → X → ℝ := fun N x ↦
    (Nat.card (SurjFromFree N (G x)) : ℝ) /
      ((Nat.card (G x) : ℝ) ^ N) * (Nat.card (G x ≃+ G x) : ℝ)⁻¹
  have hpointwise : ∀ x : X,
      Tendsto (fun N ↦ f N x) atTop (𝓝 ((Nat.card (G x ≃+ G x) : ℝ)⁻¹)) := fun x ↦ by
    have : Finite (G x) := hG.finite x
    simpa only [f, one_mul] using
      (tendsto_natCard_surjective_hom_div_pow (G x)).mul_const ((Nat.card (G x ≃+ G x) : ℝ)⁻¹)
  have hdom : ∀ᶠ N in atTop, ∀ x : X, ‖f N x‖ ≤ (Nat.card (G x ≃+ G x) : ℝ)⁻¹ :=
    Eventually.of_forall fun N x ↦ by
      have : Finite (G x) := hG.finite x
      have hnn : 0 ≤ f N x := by dsimp only [f]; positivity
      rw [Real.norm_of_nonneg hnn]
      have hpos : (0 : ℝ) < (Nat.card (G x) : ℝ) ^ N :=
        pow_pos (Nat.cast_pos.mpr Nat.card_pos) N
      have hratio : (Nat.card (SurjFromFree N (G x)) : ℝ) / ((Nat.card (G x) : ℝ) ^ N) ≤ 1 :=
        (div_le_one hpos).mpr (by exact_mod_cast natCard_surjective_hom_le N (G x))
      calc f N x ≤ 1 * (Nat.card (G x ≃+ G x) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (Nat.card (G x ≃+ G x) : ℝ)⁻¹ := one_mul _
  have htend_lhs : Tendsto (fun N ↦ ∑' x : X, f N x) atTop
      (𝓝 (∑' x : X, (Nat.card (G x ≃+ G x) : ℝ)⁻¹)) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hpointwise hdom
  have hstage : ∀ N : ℕ, (∑' x : X, f N x) =
      ∏ k ∈ Finset.range N, (1 - ((p : ℝ) ^ (k + 1))⁻¹)⁻¹ :=
    fun N ↦ (hasSum_surj_density_mul_inv_addAut hp hG N).tsum_eq
  have htend_rhs : Tendsto (fun N ↦ ∑' x : X, f N x) atTop (𝓝 (cohenLenstraConst p)⁻¹) := by
    simp_rw [hstage]
    exact (hasProd_inv_cohenLenstraConst hp).tendsto_prod_nat
  have heq : (∑' x : X, (Nat.card (G x ≃+ G x) : ℝ)⁻¹) = (cohenLenstraConst p)⁻¹ :=
    tendsto_nhds_unique htend_lhs htend_rhs
  exact heq ▸ hbound_sum.hasSum

/-- Infinite-sum form of Hall's identity:
$\sum_{x \in X} |\mathrm{Aut}(G_x)|^{-1} = \eta_\infty(p)^{-1}$. -/
theorem tsum_inv_natCard_addAut {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) :
    (∑' x : X, (Nat.card (G x ≃+ G x) : ℝ)⁻¹) = (cohenLenstraConst p)⁻¹ :=
  (hasSum_inv_natCard_addAut hp hG).tsum_eq

/-- **Normalization of the Cohen--Lenstra weights**: for every prime $p$ and every complete system
of finite abelian $p$-group representatives `G : X → Type u`,
$\sum_{x \in X} w_p(G_x) = 1$. -/
theorem hasSum_cohenLenstraWeight_one {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) :
    HasSum (fun x : X ↦ (have := hG.finite x; cohenLenstraWeight p (G x))) 1 := by
  have h := (hasSum_inv_natCard_addAut hp hG).mul_left (cohenLenstraConst p)
  rw [mul_inv_cancel₀ (cohenLenstraConst_pos hp).ne'] at h
  exact h.congr_fun fun x ↦ by
    have := hG.finite x
    exact cohenLenstraWeight_def p (G x)

/-- Infinite-sum form of the Cohen--Lenstra normalization: $\sum_{x \in X} w_p(G_x) = 1$. -/
theorem tsum_cohenLenstraWeight {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) :
    (∑' x : X, (have := hG.finite x; cohenLenstraWeight p (G x))) = 1 :=
  (hasSum_cohenLenstraWeight_one hp hG).tsum_eq

/-! ### 4. Canonical Cohen--Lenstra probability mass function -/

/-- The canonical **Cohen--Lenstra probability mass function** on any complete system `G : X →
Type u` of isomorphism-class representatives of finite additive abelian $p$-groups ($p$ prime),
assigning to each $x \in X$ probability $\eta_\infty(p)\,|\mathrm{Aut}(G_x)|^{-1}$. -/
noncomputable def cohenLenstraPMF {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) : PMF X :=
  ⟨fun x ↦ ENNReal.ofReal (have := hG.finite x; cohenLenstraWeight p (G x)), by
    have hnn (x : X) : 0 ≤ (have := hG.finite x; cohenLenstraWeight p (G x)) := by
      have := hG.finite x
      exact (cohenLenstraWeight_pos hp (G x)).le
    let w : X → ℝ≥0 := fun x ↦ ⟨(have := hG.finite x; cohenLenstraWeight p (G x)), hnn x⟩
    have hw : HasSum w 1 := by
      rw [← NNReal.hasSum_coe]
      exact hasSum_cohenLenstraWeight_one hp hG
    have henn : HasSum (fun x ↦ (w x : ℝ≥0∞)) 1 := ENNReal.hasSum_coe.mpr hw
    exact henn.congr_fun fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hnn x)⟩

/-- Pointwise evaluation of `cohenLenstraPMF` in `ℝ≥0∞`. -/
theorem cohenLenstraPMF_apply {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) (x : X) :
    cohenLenstraPMF hp hG x =
      ENNReal.ofReal (have := hG.finite x; cohenLenstraWeight p (G x)) := by
  rfl

/-- Real-valued pointwise mass of `cohenLenstraPMF` at $x \in X$. -/
@[simp, grind =]
theorem cohenLenstraPMF_toReal {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) (x : X) :
    (cohenLenstraPMF hp hG x).toReal = (have := hG.finite x; cohenLenstraWeight p (G x)) := by
  rw [cohenLenstraPMF_apply]
  have := hG.finite x
  exact ENNReal.toReal_ofReal (cohenLenstraWeight_pos hp (G x)).le

/-- Every isomorphism class of finite abelian $p$-groups carries strictly positive Cohen--Lenstra
mass. -/
theorem cohenLenstraPMF_pos {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) (x : X) :
    0 < cohenLenstraPMF hp hG x := by
  rw [cohenLenstraPMF_apply]
  have := hG.finite x
  exact ENNReal.ofReal_pos.mpr (cohenLenstraWeight_pos hp (G x))

/-- The support of `cohenLenstraPMF` is all of `X`. -/
@[simp, grind =]
theorem support_cohenLenstraPMF {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) :
    (cohenLenstraPMF hp hG).support = Set.univ := by
  ext x
  have hpos := cohenLenstraPMF_pos hp hG x
  simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  exact hpos.ne'

/-- For every real exponent $s > 0$, the $s$-th powers of the real probability weights of
`cohenLenstraPMF` are summable (in particular, `cohenLenstraPMF` has finite Rényi and Shannon
entropies of all positive orders). -/
theorem summable_cohenLenstraPMF_toReal_rpow {p : ℕ} (hp : p.Prime) {X : Type*} {G : X → Type u}
    [∀ x, AddCommGroup (G x)] (hG : IsFiniteAbelianPGroupReps p G) {s : ℝ} (hs : 0 < s) :
    Summable (fun x : X ↦ (cohenLenstraPMF hp hG x).toReal ^ s) := by
  simpa only [cohenLenstraPMF_toReal] using summable_cohenLenstraWeight_rpow hp hG hs

end PaperLib.NumberTheory.CohenLenstra

module

public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Hall Subgroup Arithmetic, Functoriality, and Abelian Schur–Zassenhaus Conjugacy

Arithmetic, functoriality, and abelian Schur–Zassenhaus complement conjugacy for Hall subgroups:

- **Functoriality**: quotients, multiplicative equivalences, conjugation, and restriction to
  intermediate subgroups preserve Hall $\pi$-subgroups.
- **Arithmetic & Sylow bridge**: equivalence between `IsHallPiSubgroup` and `IsHallSubgroup`,
  prime-factorization characterization and exact $\pi$-part cardinality formula, and identification
  of Hall $\{p\}$-subgroups with Sylow $p$-subgroups.
- **Abelian Schur–Zassenhaus conjugacy**: complements and homomorphic sections to a finite-index
  abelian normal subgroup of coprime order and index are conjugate by an element of $N$.

## Main declarations

- `Subgroup.IsHallPiSubgroup.map_quotient`, `Subgroup.IsHallPiSubgroup.map_mulEquiv`,
  `Subgroup.isHallPiSubgroup_map_mulEquiv_iff`, `Subgroup.IsHallPiSubgroup.conj_smul`,
  `Subgroup.IsHallPiSubgroup.subgroupOf`.
- `Subgroup.IsHallPiSubgroup.isHallSubgroup`, `Subgroup.IsHallSubgroup.isHallPiSubgroup_setOf_dvd`,
  `Subgroup.isHallPiSubgroup_iff_factorization`, `Subgroup.IsHallPiSubgroup.natCard_eq_prod`,
  `Subgroup.IsHallPiSubgroup.natCard_eq`, `Subgroup.isHallPiSubgroup_singleton_iff`.
- `Subgroup.IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime`,
  `Subgroup.exists_conj_comp_eq_of_isMulCommutative_of_coprime`.
-/

@[expose] public section

open scoped Pointwise IsMulCommutative

namespace Subgroup

/-! ### 1. Hall subgroup arithmetic and functoriality -/

section HallFunctorial

variable {π : Set ℕ} {G G' : Type*} [Group G] [Group G'] {H K : Subgroup G}

/-- The underlying subgroup of a Hall $\pi$-subgroup is a $\pi$-group. -/
theorem IsHallPiSubgroup.isPiGroup (hH : H.IsHallPiSubgroup π) : IsPiGroup π H :=
  hH.1

/-- Every Hall $\pi$-subgroup has finite (non-zero) index in $G$. -/
theorem IsHallPiSubgroup.index_ne_zero (hH : H.IsHallPiSubgroup π) : H.index ≠ 0 :=
  hH.2.1

/-- No prime in $\pi$ divides the index of a Hall $\pi$-subgroup. -/
theorem IsHallPiSubgroup.not_dvd_index (hH : H.IsHallPiSubgroup π) {p : ℕ}
    (hp : p.Prime) (hpπ : p ∈ π) : ¬ p ∣ H.index :=
  hH.2.2 p hp hpπ

/-- Quotient image: if $H \le G$ is a Hall $\pi$-subgroup and $N \trianglelefteq G$, then
$H N / N$ (`H.map (QuotientGroup.mk' N)`) is a Hall $\pi$-subgroup of $G / N$. -/
theorem IsHallPiSubgroup.map_quotient (hH : H.IsHallPiSubgroup π) (N : Subgroup G) [N.Normal] :
    (H.map (QuotientGroup.mk' N)).IsHallPiSubgroup π := by
  have hdvd_idx : (H.map (QuotientGroup.mk' N)).index ∣ H.index :=
    H.index_map_dvd (QuotientGroup.mk'_surjective N)
  refine ⟨hH.isPiGroup.map (QuotientGroup.mk' N), ?_, fun p hp hpπ hdvd ↦ ?_⟩
  · intro h0
    exact hH.index_ne_zero (zero_dvd_iff.mp (h0 ▸ hdvd_idx))
  · exact hH.not_dvd_index hp hpπ (hdvd.trans hdvd_idx)

/-- Group isomorphisms transport Hall $\pi$-subgroups. -/
theorem IsHallPiSubgroup.map_mulEquiv (hH : H.IsHallPiSubgroup π) (e : G ≃* G') :
    (H.map e.toMonoidHom).IsHallPiSubgroup π := by
  refine ⟨hH.isPiGroup.of_equiv (e.subgroupMap H), ?_,
    fun p hp hpπ hdvd ↦ hH.not_dvd_index hp hpπ ?_⟩
  · simpa [H.index_map_equiv e] using hH.index_ne_zero
  · rwa [← H.index_map_equiv e]

/-- Equivalence invariance of `IsHallPiSubgroup` under `MulEquiv`. -/
theorem isHallPiSubgroup_map_mulEquiv_iff (e : G ≃* G') :
    (H.map e.toMonoidHom).IsHallPiSubgroup π ↔ H.IsHallPiSubgroup π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hm := h.map_mulEquiv e.symm
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  rwa [map_map, hcomp, map_id] at hm

/-- Conjugation preserves Hall $\pi$-subgroups. -/
theorem IsHallPiSubgroup.conj_smul (hH : H.IsHallPiSubgroup π) (g : G) :
    (MulAut.conj g • H).IsHallPiSubgroup π :=
  hH.map_mulEquiv (MulAut.conj g)

/-- Restriction to an intermediate subgroup: if $H$ is a Hall $\pi$-subgroup of $G$ and
$H \le K \le G$, then `H.subgroupOf K` is a Hall $\pi$-subgroup of $K$. -/
theorem IsHallPiSubgroup.subgroupOf (hH : H.IsHallPiSubgroup π) (hle : H ≤ K) :
    (H.subgroupOf K).IsHallPiSubgroup π := by
  have hdvd_idx : (H.subgroupOf K).index ∣ H.index := Subgroup.relIndex_dvd_index_of_le hle
  refine ⟨hH.isPiGroup.of_equiv (Subgroup.subgroupOfEquivOfLe hle).symm, ?_,
    fun p hp hpπ hdvd ↦ hH.not_dvd_index hp hpπ (hdvd.trans hdvd_idx)⟩
  intro h0
  exact hH.index_ne_zero (zero_dvd_iff.mp (h0 ▸ hdvd_idx))

end HallFunctorial

section HallBasic

variable {π : Set ℕ} {G : Type*} [Group G] [Finite G] {H H₁ H₂ : Subgroup G}

/-- Every Hall $\pi$-subgroup of a finite group is a Hall subgroup. -/
theorem IsHallPiSubgroup.isHallSubgroup (hH : H.IsHallPiSubgroup π) : H.IsHallSubgroup := by
  rw [isHallSubgroup_iff_of_finite]
  by_contra hncop
  obtain ⟨p, hp, hdvd_card, hdvd_idx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  exact hH.not_dvd_index hp ((isPiGroup_iff_prime_dvd_card.mp hH.isPiGroup) p hp hdvd_card) hdvd_idx

/-- Conversely, every Hall subgroup $H \le G$ is a Hall $\pi$-subgroup for the set of divisors of
`Nat.card H`. -/
theorem IsHallSubgroup.isHallPiSubgroup_setOf_dvd (hH : H.IsHallSubgroup) :
    H.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card H} := by
  rw [isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p _ hdvd ↦ hdvd, fun p hp hdvd_card hdvd_idx ↦ ?_⟩
  exact hp.not_dvd_one (hH.2.2.gcd_eq_one ▸ Nat.dvd_gcd hdvd_card hdvd_idx)

/-- Prime-factorization characterization of Hall $\pi$-subgroups: $H \le G$ is a Hall
$\pi$-subgroup if and only if for every prime $p$, the $p$-adic valuation of $|H|$ equals that of
$|G|$ when $p \in \pi$ and $0$ otherwise. -/
theorem isHallPiSubgroup_iff_factorization [DecidablePred (· ∈ π)] :
    H.IsHallPiSubgroup π ↔
      ∀ p : ℕ, p.Prime →
        (Nat.card H).factorization p = if p ∈ π then (Nat.card G).factorization p else 0 := by
  have hcardG : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hcardH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hindH : H.index ≠ 0 := H.index_ne_zero_of_finite
  have hmul : (Nat.card G).factorization = (Nat.card H).factorization + H.index.factorization := by
    rw [← H.card_mul_index, Nat.factorization_mul hcardH hindH]
  constructor
  · intro hH p hp
    split_ifs with hpπ
    · have hndvd : ¬ p ∣ H.index := hH.not_dvd_index hp hpπ
      have h0 : H.index.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      have hadd := DFunLike.congr_fun hmul p
      simp only [add_apply, h0, add_zero] at hadd
      exact hadd.symm
    · have hndvd : ¬ p ∣ Nat.card H := fun hdvd ↦
        hpπ ((isPiGroup_iff_prime_dvd_card.mp hH.1) p hp hdvd)
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
  · intro hfac
    rw [isHallPiSubgroup_iff_of_finite]
    refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p hp hpπ hdvd ↦ ?_⟩
    · by_contra hpπ
      have hpos : 0 < (Nat.card H).factorization p := hp.factorization_pos_of_dvd hcardH hdvd
      have h0 := hfac p hp
      rw [ite_eq_right hpπ] at h0
      omega
    · have hpos : 0 < H.index.factorization p := hp.factorization_pos_of_dvd hindH hdvd
      have hadd := DFunLike.congr_fun hmul p
      rw [add_apply, hfac p hp, ite_eq_left hpπ] at hadd
      omega

/-- The cardinality of any Hall $\pi$-subgroup $H \le G$ equals the $\pi$-part
$\prod_{p \in \mathrm{primeFactors}(|G|) \cap \pi} p^{v_p(|G|)}$ of $|G|$. -/
theorem IsHallPiSubgroup.natCard_eq_prod [DecidablePred (· ∈ π)] (hH : H.IsHallPiSubgroup π) :
    Nat.card H =
      ∏ p ∈ (Nat.card G).primeFactors.filter (· ∈ π), p ^ (Nat.card G).factorization p := by
  have hcardH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hcardG : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hsub : (Nat.card H).primeFactors ⊆ (Nat.card G).primeFactors.filter (· ∈ π) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvdH : p ∣ Nat.card H := Nat.dvd_of_mem_primeFactors hp
    rw [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hdvdH.trans H.card_subgroup_dvd_card, hcardG⟩,
      (isPiGroup_iff_prime_dvd_card.mp hH.1) p hp_prime hdvdH⟩
  refine (Nat.prod_primeFactors_pow_factorization hcardH).trans ?_
  refine (Finset.prod_subset hsub ?_).trans (Finset.prod_congr rfl ?_)
  · intro p hp hnot
    rw [Finset.mem_filter] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have h0 : (Nat.card H).factorization p = 0 := by
      by_contra hne
      exact hnot (Nat.mem_primeFactors.mpr ⟨hp_prime,
        Nat.dvd_of_factorization_pos hne, hcardH⟩)
    rw [h0, pow_zero]
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hf := (isHallPiSubgroup_iff_factorization.mp hH) p hp_prime
    rw [ite_eq_left hp.2] at hf
    rw [hf]

/-- Any two Hall $\pi$-subgroups of $G$ have equal cardinality. -/
theorem IsHallPiSubgroup.natCard_eq (h₁ : H₁.IsHallPiSubgroup π) (h₂ : H₂.IsHallPiSubgroup π) :
    Nat.card H₁ = Nat.card H₂ := by
  classical
  exact (h₁.natCard_eq_prod).trans (h₂.natCard_eq_prod).symm

/-- Bridge to `Sylow`: for a prime $p$, Hall $\{p\}$-subgroups of $G$ are precisely the underlying
subgroups of Sylow $p$-subgroups of $G$. -/
theorem isHallPiSubgroup_singleton_iff {p : ℕ} [hp : Fact p.Prime] :
    H.IsHallPiSubgroup {p} ↔ ∃ P : Sylow p G, (P : Subgroup G) = H := by
  classical
  constructor
  · intro hH
    have hP : IsPGroup p H := isPiGroup_singleton_iff_isPGroup.mp hH.1
    obtain ⟨P, hHP⟩ := hP.exists_le_sylow
    refine ⟨P, (Subgroup.eq_of_le_of_card_ge hHP ?_).symm⟩
    rw [P.card_eq_multiplicity]
    have hf := (isHallPiSubgroup_iff_factorization.mp hH) p hp.out
    rw [ite_eq_left (Set.mem_singleton p)] at hf
    have hdvd : p ^ (Nat.card H).factorization p ∣ Nat.card H := Nat.ordProj_dvd _ _
    rw [hf] at hdvd
    exact Nat.le_of_dvd Nat.card_pos hdvd
  · rintro ⟨P, rfl⟩
    exact isHallPiSubgroup_iff_of_finite.mpr
      ⟨isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup, fun q _ hq ↦
        (Set.mem_singleton_iff.mp hq) ▸ P.not_dvd_index⟩

end HallBasic

/-! ### 2. Abelian Schur–Zassenhaus conjugacy -/

section SchurZassenhausConjugacy

open MulOpposite MulAction Subgroup.leftTransversals

/-- **Abelian Schur–Zassenhaus Conjugacy Theorem**: if $N \trianglelefteq G$ is a finite-index
abelian normal subgroup whose order `Nat.card N` is coprime to its index `N.index`, then any two
right complements $K_1, K_2$ of $N$ in $G$ are conjugate by an element of $N$. -/
theorem IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime {G : Type*} [Group G]
    {N K₁ K₂ : Subgroup G} [N.Normal] [IsMulCommutative N] [N.FiniteIndex]
    (hcop : (Nat.card N).Coprime N.index)
    (h₁ : N.IsComplement' K₁) (h₂ : N.IsComplement' K₂) :
    ∃ n ∈ N, MulAut.conj n • K₁ = K₂ := by
  have eq_stab : ∀ (K : Subgroup G) (hK : N.IsComplement' K),
      ∃ α : N.QuotientDiff, K = stabilizer G α := by
    intro K hK
    let T : N.LeftTransversal := ⟨(K : Set G), hK.symm⟩
    let α : N.QuotientDiff := Quotient.mk'' T
    refine ⟨α, ?_⟩
    have hle : K ≤ stabilizer G α := by
      intro k hk
      rw [mem_stabilizer_iff]
      have hT : op k⁻¹ • T = T := by
        ext x
        change x ∈ op k⁻¹ • (K : Set G) ↔ x ∈ (K : Set G)
        rw [Set.mem_smul_set_iff_inv_smul_mem, ← MulOpposite.op_inv, inv_inv,
          smul_eq_mul_unop, MulOpposite.unop_op]
        exact K.mul_mem_cancel_right hk
      exact congrArg Quotient.mk'' hT
    have hstab : N.IsComplement' (stabilizer G α) := isComplement'_stabilizer_of_coprime hcop
    refine le_antisymm hle (fun g hg ↦ ?_)
    obtain ⟨⟨n, k⟩, rfl⟩ := hK.2 g
    have hk_mem : (k : G) ∈ stabilizer G α := hle k.property
    have hn_mem : (n : G) ∈ stabilizer G α := by
      simpa using (stabilizer G α).mul_mem hg ((stabilizer G α).inv_mem hk_mem)
    have hn_disj : (n : G) = 1 :=
      Subgroup.disjoint_def.mp hstab.disjoint n.property hn_mem
    simp [hn_disj]
  obtain ⟨α₁, rfl⟩ := eq_stab K₁ h₁
  obtain ⟨α₂, rfl⟩ := eq_stab K₂ h₂
  obtain ⟨n, hn⟩ := Subgroup.exists_smul_eq hcop α₁ α₂
  refine ⟨n, n.property, ?_⟩
  have hsmul : (n : G) • α₁ = α₂ := hn
  rw [← hsmul]
  ext g
  simp [mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

/-- **Abelian Schur–Zassenhaus Section Conjugacy**: if $N \trianglelefteq G$ is a finite-index
abelian normal subgroup with `(Nat.card N).Coprime N.index`, then any two homomorphic sections
$s_1, s_2 : G / N \to^* G$ of `QuotientGroup.mk' N` have $N$-conjugate images and satisfy
`(MulAut.conj n).toMonoidHom.comp s₁ = s₂` for some $n \in N$. -/
theorem exists_conj_comp_eq_of_isMulCommutative_of_coprime {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] [IsMulCommutative N] [N.FiniteIndex]
    (hcop : (Nat.card N).Coprime N.index)
    {s₁ s₂ : G ⧸ N →* G}
    (hs₁ : (QuotientGroup.mk' N).comp s₁ = MonoidHom.id (G ⧸ N))
    (hs₂ : (QuotientGroup.mk' N).comp s₂ = MonoidHom.id (G ⧸ N)) :
    ∃ n ∈ N, MulAut.conj n • s₁.range = s₂.range ∧
      (MulAut.conj n).toMonoidHom.comp s₁ = s₂ := by
  have hcomp_sec : ∀ (s : G ⧸ N →* G),
      (QuotientGroup.mk' N).comp s = MonoidHom.id (G ⧸ N) → N.IsComplement' s.range := by
    intro s hs
    refine isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff_inf_le]
      rintro x ⟨hxN, y, rfl⟩
      have hy : y = 1 := by
        have h1 : QuotientGroup.mk' N (s y) = y := DFunLike.congr_fun hs y
        exact h1.symm.trans ((QuotientGroup.eq_one_iff (s y)).mpr hxN)
      rw [hy, map_one]
      exact Subgroup.one_mem ⊥
    · ext g
      simp only [Set.mem_univ, iff_true]
      refine Set.mem_mul.mpr ⟨g * (s (QuotientGroup.mk' N g))⁻¹, ?_,
        s (QuotientGroup.mk' N g), ⟨QuotientGroup.mk' N g, rfl⟩, inv_mul_cancel_right _ _⟩
      have hsec : QuotientGroup.mk' N (s (QuotientGroup.mk' N g)) = QuotientGroup.mk' N g :=
        DFunLike.congr_fun hs (QuotientGroup.mk' N g)
      have h1 : QuotientGroup.mk' N (g * (s (QuotientGroup.mk' N g))⁻¹) = 1 := by
        rw [map_mul, map_inv, hsec, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff _).mp h1
  have hc₁ : N.IsComplement' s₁.range := hcomp_sec s₁ hs₁
  have hc₂ : N.IsComplement' s₂.range := hcomp_sec s₂ hs₂
  obtain ⟨n, hn, hrange⟩ :=
    IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime hcop hc₁ hc₂
  refine ⟨n, hn, hrange, DFunLike.ext _ _ fun q ↦ ?_⟩
  change MulAut.conj n (s₁ q) = s₂ q
  have hmem₁ : MulAut.conj n (s₁ q) ∈ s₂.range :=
    hrange ▸ Subgroup.smul_mem_pointwise_smul (s₁ q) (MulAut.conj n) s₁.range ⟨q, rfl⟩
  have hmem₂ : s₂ q ∈ s₂.range := ⟨q, rfl⟩
  have hdiff_range : MulAut.conj n (s₁ q) * (s₂ q)⁻¹ ∈ s₂.range :=
    s₂.range.mul_mem hmem₁ (s₂.range.inv_mem hmem₂)
  have hdiff_N : MulAut.conj n (s₁ q) * (s₂ q)⁻¹ ∈ N := by
    have hn1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    have hq₁ : QuotientGroup.mk' N (s₁ q) = q := DFunLike.congr_fun hs₁ q
    have hq₂ : QuotientGroup.mk' N (s₂ q) = q := DFunLike.congr_fun hs₂ q
    have h1 : QuotientGroup.mk' N (MulAut.conj n (s₁ q) * (s₂ q)⁻¹) = 1 := by
      rw [map_mul, map_inv, MulAut.conj_apply, map_mul, map_mul, map_inv, hn1, hq₁, hq₂]
      simp
    exact (QuotientGroup.eq_one_iff _).mp h1
  have htriv : MulAut.conj n (s₁ q) * (s₂ q)⁻¹ = 1 :=
    Subgroup.mem_bot.mp (disjoint_iff_inf_le.mp hc₂.disjoint ⟨hdiff_N, hdiff_range⟩)
  exact mul_inv_eq_one.mp htriv

end SchurZassenhausConjugacy

end Subgroup

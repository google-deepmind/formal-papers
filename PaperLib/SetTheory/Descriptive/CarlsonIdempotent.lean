module

public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UnitInterval

import Mathlib.Combinatorics.Hindman
import Mathlib.Order.Filter.Pi
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Compactification.StoneCech

/-!
# Carlson Minimal Idempotent Ultrafilters and Uniform Convergence on Cantor Cubes

This module formalizes Carlson's minimal idempotent ultrafilter construction over growing finite
alphabets and applies it to extract uniformly convergent subsequences of arbitrary sequences of
continuous functions $f_n : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$ on
embedded Cantor cubes $\prod_{m \in \mathbb{N}} e_m(2^{\mathbb{N}})$.

## Main declarations

- `PaperLib.SetTheory.Descriptive.laver_uniform_convergence`: for every sequence of continuous
  functions $f_n : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$, there exist an
  infinite subset $N \in [\mathbb{N}]^\infty$, continuous injective embeddings
  $e_m : (\mathbb{N} \to \mathrm{Bool}) \to (\mathbb{N} \to \mathrm{Bool})$, and a continuous
  map $g : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$ such that
  $(z \mapsto f_{N(k)}(m \mapsto e_m(z_m)))_{k \in \mathbb{N}}$ converges uniformly to $g$.

## References

- T. J. Carlson, *Some unifying principles in Ramsey theory*, Discrete Math. 68 (1988), no. 2–3,
  117–169, DOI: `10.1016/0012-365X(88)90105-7`.
- R. Laver, *Products of infinitely many perfect trees*, J. London Math. Soc. (2) 29 (1984),
  no. 3, 385–396, DOI: `10.1112/jlms/s2-29.3.385`.
- S. Todorcevic, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies 174, Princeton
  University Press, 2010, DOI: `10.1515/9781400835409`.
-/

public section

open Filter Function Set TopologicalSpace Topology

namespace PaperLib.SetTheory.Descriptive

section CarlsonUltrafilters

attribute [local instance] Ultrafilter.semigroup

private lemma exists_minimal_left_ideal_idempotent {M : Type*} [Nonempty M] [Semigroup M]
    [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (hcont : ∀ r : M, Continuous (· * r)) :
    ∃ (L : Set M) (e : M),
      e ∈ L ∧ e * e = e ∧
      (∀ x : M, ∀ y ∈ L, x * y ∈ L) ∧
      (∀ q ∈ L, e * q = q → q * q = q → q = e) := by
  let S : Set (Set M) := {L | IsClosed L ∧ L.Nonempty ∧ ∀ x : M, ∀ y ∈ L, x * y ∈ L}
  have hS_chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hch
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · exact ⟨Set.univ, ⟨isClosed_univ, Set.univ_nonempty, fun _ _ _ ↦ trivial⟩, by simp⟩
    · refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs ↦ (hcS hs).1, ?_, fun x y hy ↦ ?_⟩,
        fun s hs ↦ Set.sInter_subset_of_mem hs⟩
      · convert @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ _ _
          hcne.coe_sort ((↑) : c → Set M) ?_ ?_ ?_ ?_
        · exact Set.sInter_eq_iInter
        · exact DirectedOn.directed_val (IsChain.directedOn hch.symm)
        · exact fun i ↦ (hcS i.prop).2.1
        · exact fun i ↦ (hcS i.prop).1.isCompact
        · exact fun i ↦ (hcS i.prop).1
      · rw [Set.mem_sInter] at hy ⊢
        exact fun s hs ↦ (hcS hs).2.2 x y (hy s hs)
  obtain ⟨L, hLS, hLmin⟩ := zorn_superset S hS_chain
  obtain ⟨e, heL, he_idem⟩ := exists_idempotent_in_compact_subsemigroup hcont L hLS.2.1
    hLS.1.isCompact (fun x _ y hy ↦ hLS.2.2 x y hy)
  refine ⟨L, e, heL, he_idem, hLS.2.2, fun q hqL heq hqq ↦ ?_⟩
  let Lq : Set M := (· * q) '' Set.univ
  have hLq_sub : Lq ⊆ L := by
    rintro _ ⟨x, -, rfl⟩
    exact hLS.2.2 x q hqL
  have hLq_mem : Lq ∈ S := by
    refine ⟨(isCompact_univ.image (hcont q)).isClosed, ⟨e * q, e, trivial, rfl⟩, ?_⟩
    rintro x _ ⟨y, -, rfl⟩
    exact ⟨x * y, trivial, by simp [mul_assoc]⟩
  have hLq_eq : Lq = L := Set.Subset.antisymm hLq_sub (hLmin hLq_mem hLq_sub)
  have heLq : e ∈ Lq := hLq_eq.symm ▸ heL
  obtain ⟨z, -, hz⟩ := heLq
  dsimp only at hz
  calc q = e * q := heq.symm
    _ = (z * q) * q := by rw [hz]
    _ = z * (q * q) := mul_assoc z q q
    _ = z * q := by rw [hqq]
    _ = e := hz

private abbrev LaverLetter := Finset ℕ

private abbrev LaverWord := {l : List LaverLetter // l ≠ []}

private abbrev LaverSymWord := {l : List (Option LaverLetter) // l ≠ []}

private instance : Semigroup LaverWord where
  mul u v := ⟨u.val ++ v.val, List.append_ne_nil_of_left_ne_nil u.property v.val⟩
  mul_assoc u v w := Subtype.ext (List.append_assoc u.val v.val w.val)

private instance : Semigroup LaverSymWord where
  mul u v := ⟨u.val ++ v.val, List.append_ne_nil_of_left_ne_nil u.property v.val⟩
  mul_assoc u v w := Subtype.ext (List.append_assoc u.val v.val w.val)

private instance : Nonempty LaverWord := ⟨⟨[∅], by simp⟩⟩

private instance : Nonempty LaverSymWord := ⟨⟨[none], by simp⟩⟩

private def isVarWord (w : LaverSymWord) : Prop := none ∈ w.val

private def embedWord (u : LaverWord) : LaverSymWord :=
  ⟨u.val.map some, by simp [u.property]⟩

private def substWord (a : LaverLetter) (w : LaverSymWord) : LaverWord :=
  ⟨w.val.map (Option.elim' a id), by simp [w.property]⟩

private lemma substWord_mul (a : LaverLetter) (u v : LaverSymWord) :
    substWord a (u * v) = substWord a u * substWord a v :=
  Subtype.ext List.map_append

private lemma substWord_embedWord (a : LaverLetter) (u : LaverWord) :
    substWord a (embedWord u) = u := by
  apply Subtype.ext
  have hfun : (Option.elim' a id ∘ some : LaverLetter → LaverLetter) = id := funext fun _ ↦ rfl
  simp [substWord, embedWord, hfun]

private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦
    ultrafilter_isOpen_basic (f ⁻¹' s)

private lemma ultrafilter_map_mul {α β : Type*} [Semigroup α] [Semigroup β]
    (f : α → β) (hf : ∀ x y, f (x * y) = f x * f y) (U V : Ultrafilter α) :
    (U * V).map f = U.map f * V.map f := by
  apply Ultrafilter.coe_inj.mp
  refine Filter.ext' fun p ↦ ?_
  change (∀ᶠ x in U, ∀ᶠ y in V, p (f (x * y))) ↔ ∀ᶠ x in U, ∀ᶠ y in V, p (f x * f y)
  simp [hf]

private lemma exists_carlson_ultrafilters :
    ∃ (E : Ultrafilter LaverWord) (F : Ultrafilter LaverSymWord),
      E * E = E ∧
      {w : LaverSymWord | isVarWord w} ∈ F ∧
      ∀ a : LaverLetter, F.map (substWord a) = E := by
  obtain ⟨L, E, hEL, hE_idem, hL_ideal, hL_uniq⟩ :=
    exists_minimal_left_ideal_idempotent (@Ultrafilter.continuous_mul_left LaverWord _)
  let V : Set (Ultrafilter LaverSymWord) := {U | {w : LaverSymWord | isVarWord w} ∈ U}
  have hV_cl : IsClosed V := ultrafilter_isClosed_basic _
  have hV_ne : V.Nonempty := ⟨pure ⟨[none], by simp⟩, by simp [V, isVarWord]⟩
  have hV_mul_left : ∀ U : Ultrafilter LaverSymWord, ∀ W ∈ V, U * W ∈ V := by
    intro U W hW
    change ∀ᶠ x in U, ∀ᶠ y in W, isVarWord (x * y)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    filter_upwards [hW] with y hy
    exact List.mem_append_right x.val hy
  have hV_mul_right : ∀ U ∈ V, ∀ W : Ultrafilter LaverSymWord, U * W ∈ V := by
    intro U hU W
    change ∀ᶠ x in U, ∀ᶠ y in W, isVarWord (x * y)
    filter_upwards [hU] with x hx
    exact Filter.Eventually.of_forall fun y ↦ List.mem_append_left y.val hx
  let E' : Ultrafilter LaverSymWord := E.map embedWord
  have hE'_subst : ∀ a : LaverLetter, E'.map (substWord a) = E := fun a ↦ by
    rw [Ultrafilter.map_map]
    have hcomp : substWord a ∘ embedWord = id := funext (substWord_embedWord a)
    simp [hcomp]
  let vecH : Ultrafilter LaverSymWord → (LaverLetter → Ultrafilter LaverWord) :=
    fun U a ↦ U.map (substWord a)
  have hvecH_cont : Continuous vecH :=
    continuous_pi fun a ↦ continuous_ultrafilter_map (substWord a)
  have hvecH_mul : ∀ U W : Ultrafilter LaverSymWord, vecH (U * W) = vecH U * vecH W := by
    intro U W
    funext a
    exact ultrafilter_map_mul (substWord a) (substWord_mul a) U W
  have hvecH_E' : vecH E' = fun _ ↦ E := funext hE'_subst
  let Te : Set (LaverLetter → Ultrafilter LaverWord) :=
    vecH '' ((· * E') '' V)
  have hTe_ne : Te.Nonempty := (hV_ne.image _).image _
  have hTe_comp : IsCompact Te :=
    (hV_cl.isCompact.image (Ultrafilter.continuous_mul_left E')).image hvecH_cont
  have hTe_mul : ∀ x ∈ Te, ∀ y ∈ Te, x * y ∈ Te := by
    rintro _ ⟨_, ⟨U₁, hU₁, rfl⟩, rfl⟩ _ ⟨_, ⟨U₂, hU₂, rfl⟩, rfl⟩
    refine ⟨(U₁ * E' * U₂) * E',
      ⟨U₁ * E' * U₂, hV_mul_right _ (hV_mul_right _ hU₁ _) _, rfl⟩, ?_⟩
    rw [mul_assoc (U₁ * E') U₂ E', hvecH_mul]
  have hpi_cont : ∀ r : LaverLetter → Ultrafilter LaverWord, Continuous (· * r) := fun r ↦
    continuous_pi fun a ↦ (Ultrafilter.continuous_mul_left (r a)).comp (continuous_apply a)
  obtain ⟨pVec, ⟨_, ⟨U₀, hU₀, rfl⟩, hpEq⟩, hp_idem⟩ :=
    exists_idempotent_in_compact_subsemigroup hpi_cont Te hTe_ne hTe_comp hTe_mul
  let F : Ultrafilter LaverSymWord := E' * (U₀ * E')
  have hF_V : F ∈ V := hV_mul_left E' (U₀ * E') (hV_mul_right U₀ hU₀ E')
  refine ⟨E, F, hE_idem, hF_V, fun a ↦ ?_⟩
  have hpa : pVec a = U₀.map (substWord a) * E := by
    have h1 := congrFun hpEq a
    dsimp only [vecH] at h1
    rw [ultrafilter_map_mul (substWord a) (substWord_mul a), hE'_subst a] at h1
    exact h1.symm
  have hpa_E : pVec a * E = pVec a := by rw [hpa, mul_assoc, hE_idem]
  have hpa_idem : pVec a * pVec a = pVec a := congrFun hp_idem a
  have hFa : F.map (substWord a) = E * pVec a := by
    change vecH F a = E * pVec a
    rw [show F = E' * (U₀ * E') from rfl, hvecH_mul, hvecH_E']
    have h1 := congrFun hpEq a
    change E * vecH (U₀ * E') a = E * pVec a
    rw [h1]
  rw [hFa]
  have hqL : E * pVec a ∈ L := by
    rw [← hpa_E, ← mul_assoc]
    exact hL_ideal (E * pVec a) E hEL
  have hEq : E * (E * pVec a) = E * pVec a := by rw [← mul_assoc, hE_idem]
  have hqq : (E * pVec a) * (E * pVec a) = E * pVec a := by
    calc (E * pVec a) * (E * pVec a) = E * (pVec a * E) * pVec a := by simp [mul_assoc]
      _ = E * pVec a * pVec a := by rw [hpa_E]
      _ = E * (pVec a * pVec a) := mul_assoc E (pVec a) (pVec a)
      _ = E * pVec a := by rw [hpa_idem]
  exact hL_uniq (E * pVec a) hqL hEq hqq

private lemma exists_modulus_continuous (f : (ℕ → (ℕ → Bool)) → unitInterval)
    (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ x y : ℕ → (ℕ → Bool),
      (∀ m < K, ∀ i < K, x m i = y m i) → dist (f x : ℝ) (f y : ℝ) < ε := by
  have hloc : ∀ x : ℕ → (ℕ → Bool), ∃ K : ℕ,
      ∀ y : ℕ → (ℕ → Bool), (∀ m < K, ∀ i < K, y m i = x m i) →
        dist (f y : ℝ) (f x : ℝ) < ε / 2 := by
    intro x
    have hpre : (fun y ↦ (f y : ℝ)) ⁻¹' Metric.ball (f x : ℝ) (ε / 2) ∈ 𝓝 x :=
      (continuous_subtypeVal.comp hf).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (half_pos hε))
    rw [nhds_pi, Filter.mem_pi'] at hpre
    obtain ⟨I, t, ht, hIt⟩ := hpre
    have hcoord : ∀ m : ℕ, ∃ J : Finset ℕ,
        {z : ℕ → Bool | ∀ i ∈ J, z i = x m i} ⊆ t m := by
      intro m
      have htm := ht m
      rw [nhds_pi, Filter.mem_pi'] at htm
      obtain ⟨J, s, hs, hJs⟩ := htm
      refine ⟨J, fun z hz ↦ hJs fun i hi ↦ ?_⟩
      simpa [hz i hi] using mem_of_mem_nhds (hs i)
    choose J hJ using hcoord
    let K : ℕ := max (I.sup id) (I.sup fun m ↦ (J m).sup id) + 1
    refine ⟨K, fun y hy ↦ ?_⟩
    apply hIt
    intro m hmI
    apply hJ m
    intro i hiJ
    have hmK : m < K := by
      have hle : m ≤ I.sup id := Finset.le_sup (f := id) hmI
      omega
    have hiK : i < K := by
      have hle1 : i ≤ (J m).sup id := Finset.le_sup (f := id) hiJ
      have hle2 : (J m).sup id ≤ I.sup fun m ↦ (J m).sup id :=
        Finset.le_sup (f := fun m ↦ (J m).sup id) hmI
      omega
    exact hy m hmK i hiK
  choose Kx hKx using hloc
  let U : (ℕ → (ℕ → Bool)) → Set (ℕ → (ℕ → Bool)) :=
    fun x ↦ {y | ∀ m < Kx x, ∀ i < Kx x, y m i = x m i}
  have hU_open : ∀ x, IsOpen (U x) := by
    intro x
    have heq : U x = ⋂ m ∈ Finset.range (Kx x),
        ⋂ i ∈ Finset.range (Kx x), {y : ℕ → (ℕ → Bool) | y m i = x m i} := by
      ext y
      simp [U]
    rw [heq]
    refine isOpen_biInter_finset fun m _ ↦ isOpen_biInter_finset fun i _ ↦ ?_
    have hcont : Continuous (fun y : ℕ → (ℕ → Bool) ↦ y m i) :=
      (continuous_apply i).comp (continuous_apply m)
    exact (isOpen_discrete ({x m i} : Set Bool)).preimage hcont
  have hcov : Set.univ ⊆ ⋃ x, U x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun _ _ _ _ ↦ rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  refine ⟨s.sup Kx, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  have hKz : Kx z ≤ s.sup Kx := Finset.le_sup (f := Kx) hzs
  have hyz : y ∈ U z := fun m hm i hi ↦ (hxy m (lt_of_lt_of_le hm hKz) i
    (lt_of_lt_of_le hi hKz)).symm.trans (hxz m hm i hi)
  calc dist (f x : ℝ) (f y : ℝ)
      ≤ dist (f x : ℝ) (f z : ℝ) + dist (f z : ℝ) (f y : ℝ) := dist_triangle _ _ _
    _ = dist (f x : ℝ) (f z : ℝ) + dist (f y : ℝ) (f z : ℝ) := by rw [dist_comm (f z : ℝ)]
    _ < ε / 2 + ε / 2 := add_lt_add (hKx z x hxz) (hKx z y hyz)
    _ = ε := add_halves ε

private def wordToPoint (u : List LaverLetter) : ℕ → (ℕ → Bool) :=
  fun m i ↦ if h : i < u.length then decide (m ∈ u[i]) else false

private def laverPrefixes : List LaverSymWord → Finset (List LaverLetter)
  | [] => {[]}
  | w :: ws =>
    (laverPrefixes ws).biUnion fun u ↦
      (Finset.powerset (Finset.range (ws.length + 1))).image fun a ↦ u ++ (substWord a w).val

private def blockStart (w : ℕ → LaverSymWord) : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockStart w j + (w j).val.length

private lemma strictMono_blockStart (w : ℕ → LaverSymWord) : StrictMono (blockStart w) :=
  strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (w j).property)

private lemma exists_lt_blockStart (w : ℕ → LaverSymWord) (i : ℕ) :
    ∃ j : ℕ, i < blockStart w (j + 1) :=
  ⟨i, lt_of_le_of_lt ((strictMono_blockStart w).id_le i)
    (strictMono_blockStart w (Nat.lt_succ_self i))⟩

private noncomputable def blockIdx (w : ℕ → LaverSymWord) (i : ℕ) : ℕ :=
  Nat.find (exists_lt_blockStart w i)

private lemma blockStart_le_and_lt (w : ℕ → LaverSymWord) (i : ℕ) :
    blockStart w (blockIdx w i) ≤ i ∧ i < blockStart w (blockIdx w i + 1) := by
  refine ⟨?_, Nat.find_spec (exists_lt_blockStart w i)⟩
  cases h : blockIdx w i with
  | zero => exact Nat.zero_le i
  | succ j =>
    have hj : j < Nat.find (exists_lt_blockStart w i) := by
      change Nat.find (exists_lt_blockStart w i) = j + 1 at h
      omega
    have hnot : ¬ i < blockStart w (j + 1) := Nat.find_min (exists_lt_blockStart w i) hj
    omega

private lemma blockIdx_eq (w : ℕ → LaverSymWord) {i j : ℕ}
    (hlo : blockStart w j ≤ i) (hhi : i < blockStart w (j + 1)) :
    blockIdx w i = j := by
  have hspec := blockStart_le_and_lt w i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : blockIdx w i + 1 ≤ j := hlt
    have := (strictMono_blockStart w).monotone hle
    omega
  · have hle : j + 1 ≤ blockIdx w i := hgt
    have := (strictMono_blockStart w).monotone hle
    omega

private noncomputable def laverEmb (w : ℕ → LaverSymWord) (m : ℕ) (z : ℕ → Bool) : ℕ → Bool :=
  fun i ↦
    let j := blockIdx w i
    let p := i - blockStart w j
    have hp : p < (w j).val.length := by
      have h : blockStart w j ≤ i ∧ i < blockStart w (j + 1) := blockStart_le_and_lt w i
      have hsucc : blockStart w (j + 1) = blockStart w j + (w j).val.length := rfl
      omega
    match (w j).val[p] with
    | some a => decide (m ∈ a)
    | none => if m ≤ j then z (j - m) else false

private lemma continuous_laverEmb (w : ℕ → LaverSymWord) (m : ℕ) :
    Continuous (laverEmb w m) := by
  refine continuous_pi fun i ↦ ?_
  dsimp only [laverEmb]
  generalize_proofs hp
  cases (w (blockIdx w i)).val[i - blockStart w (blockIdx w i)]'hp with
  | some a => exact continuous_const
  | none =>
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

private lemma injective_laverEmb (w : ℕ → LaverSymWord) (hw : ∀ j, isVarWord (w j)) (m : ℕ) :
    Injective (laverEmb w m) := by
  intro z₁ z₂ hz
  funext k
  let j := m + k
  obtain ⟨p, hp, hnone⟩ := List.mem_iff_getElem.mp (hw j)
  let i := blockStart w j + p
  have hidx : blockIdx w i = j :=
    blockIdx_eq w (Nat.le_add_right _ _) (by simpa [blockStart, i] using hp)
  have hval := congrFun hz i
  dsimp only [laverEmb] at hval
  generalize_proofs hp' at hval
  have hidx_eq : i - blockStart w (blockIdx w i) = p := by simp [i, hidx]
  have hget : (w (blockIdx w i)).val[i - blockStart w (blockIdx w i)]'hp' = none := by
    convert hnone using 1
    simp [hidx, i]
  rw [hget] at hval
  have hmj : m ≤ blockIdx w i := by rw [hidx]; omega
  have hsub : blockIdx w i - m = k := by rw [hidx]; omega
  simpa [hmj, hsub] using hval

private def laverASeq (z : ℕ → (ℕ → Bool)) (j : ℕ) : LaverLetter :=
  (Finset.range (j + 1)).filter fun m ↦ z m (j - m) = true

private def laverUSeq (w : ℕ → LaverSymWord) (z : ℕ → (ℕ → Bool)) : ℕ → List LaverLetter
  | 0 => []
  | r + 1 => laverUSeq w z r ++ (substWord (laverASeq z r) (w r)).val

private lemma length_laverUSeq (w : ℕ → LaverSymWord) (z : ℕ → (ℕ → Bool)) :
    ∀ r : ℕ, (laverUSeq w z r).length = blockStart w r
  | 0 => rfl
  | r + 1 => by
    simp [laverUSeq, blockStart, substWord, length_laverUSeq w z r]

private lemma getElem_laverUSeq (w : ℕ → LaverSymWord) (z : ℕ → (ℕ → Bool)) :
    ∀ {r j p : ℕ}, j < r → (hp : p < (w j).val.length) →
      (hi : blockStart w j + p < (laverUSeq w z r).length) →
      (laverUSeq w z r)[blockStart w j + p]'hi =
        Option.elim' (laverASeq z j) id ((w j).val[p]'hp)
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | r + 1, j, p, hj, hp, hi => by
    have hlen : (laverUSeq w z r).length = blockStart w r := length_laverUSeq w z r
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hlt' : blockStart w j + p < (laverUSeq w z r).length := by
        rw [hlen]
        have h1 : blockStart w (j + 1) ≤ blockStart w r :=
          (strictMono_blockStart w).monotone hlt
        have h2 : blockStart w (j + 1) = blockStart w j + (w j).val.length := rfl
        omega
      simp only [laverUSeq]
      rw [List.getElem_append_left hlt']
      exact getElem_laverUSeq w z hlt hp hlt'
    · have hge : (laverUSeq w z j).length ≤ blockStart w j + p := by omega
      simp only [laverUSeq]
      rw [List.getElem_append_right hge]
      simp [substWord, hlen]

private lemma laverEmb_eq_wordToPoint (w : ℕ → LaverSymWord) (z : ℕ → (ℕ → Bool))
    (r m i : ℕ) (hi : i < blockStart w r) :
    laverEmb w m (z m) i = wordToPoint (laverUSeq w z r) m i := by
  set j := blockIdx w i
  set p := i - blockStart w j
  have hbounds : blockStart w j ≤ i ∧ i < blockStart w (j + 1) := blockStart_le_and_lt w i
  have hjr : j < r := by
    by_contra hge
    have hle : blockStart w r ≤ blockStart w j :=
      (strictMono_blockStart w).monotone (Nat.le_of_not_lt hge)
    omega
  have hp : p < (w j).val.length := by
    have hsucc : blockStart w (j + 1) = blockStart w j + (w j).val.length := rfl
    omega
  have hi_len : i < (laverUSeq w z r).length := by rwa [length_laverUSeq]
  have hip : blockStart w j + p = i := Nat.add_sub_of_le hbounds.1
  have hget : (laverUSeq w z r)[i]'hi_len = Option.elim' (laverASeq z j) id ((w j).val[p]'hp) := by
    have h := getElem_laverUSeq w z hjr hp (hip.symm ▸ hi_len)
    simpa [hip] using h
  simp only [wordToPoint, hi_len, ↓reduceDIte, hget, laverEmb]
  change (match (w j).val[p]'_ with
    | some a => decide (m ∈ a)
    | none => if m ≤ j then z m (j - m) else false) =
    decide (m ∈ Option.elim' (laverASeq z j) id ((w j).val[p]'hp))
  cases (w j).val[p]'hp with
  | some a => rfl
  | none =>
    simp only [Option.elim'_none, laverASeq, Finset.mem_filter, Finset.mem_range]
    by_cases hmj : m ≤ j
    · have hm_lt : m < j + 1 := Nat.lt_succ_of_le hmj
      simp [hmj, hm_lt]
    · have hnot : ¬ m < j + 1 := by omega
      simp [hmj, hnot]

private def maxLeIdx (M : ℕ → ℕ) (len : ℕ) : ℕ :=
  if h : M 0 ≤ len then
    ((Finset.range (len + 1)).filter fun j ↦ M j ≤ len).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ len), h⟩⟩
  else 0

/-- **Uniform Convergence on Cantor Cubes via Carlson Minimal Idempotent Ultrafilters**:
for every sequence of continuous functions
$f_n : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$, there exist an infinite
subset $N \in [\mathbb{N}]^\infty$, continuous injective embeddings
$e_m : (\mathbb{N} \to \mathrm{Bool}) \to (\mathbb{N} \to \mathrm{Bool})$, and a continuous
map $g : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$ such that the pulled-back
sequence $(z \mapsto f_{N(k)}(m \mapsto e_m(z_m)))_{k \in \mathbb{N}}$ converges uniformly to $g$
on $\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})$. -/
theorem laver_uniform_convergence (f : ℕ → (ℕ → (ℕ → Bool)) → unitInterval)
    (hf : ∀ n : ℕ, Continuous (f n)) :
    ∃ (N : _root_.Descriptive.InfSubNat) (e : ℕ → (ℕ → Bool) → (ℕ → Bool))
      (g : (ℕ → (ℕ → Bool)) → unitInterval),
      (∀ m : ℕ, Continuous (e m) ∧ Injective (e m)) ∧
      Continuous g ∧
      TendstoUniformly (fun k z ↦ (f (N.enum k) (fun m ↦ e m (z m)) : ℝ))
        (fun z ↦ (g z : ℝ)) atTop := by
  choose M₀ hM₀ using fun n : ℕ ↦
    exists_modulus_continuous (f n) (hf n) (1 / ((n : ℝ) + 1)) (by positivity)
  let M : ℕ → ℕ :=
    Nat.rec (motive := fun _ ↦ ℕ) (M₀ 0 + 1) fun n acc ↦ max (acc + 1) (M₀ (n + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun n ↦ by
    change M n < max (M n + 1) (M₀ (n + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ n : ℕ, M₀ n ≤ M n := by
    intro n
    cases n with
    | zero => exact Nat.le_succ _
    | succ n => exact le_max_right _ _
  have hM_mod : ∀ (n : ℕ) (x y : ℕ → (ℕ → Bool)),
      (∀ m < M n, ∀ i < M n, x m i = y m i) →
        dist (f n x : ℝ) (f n y : ℝ) < 1 / ((n : ℝ) + 1) := fun n x y hxy ↦
    hM₀ n x y fun m hm i hi ↦
      hxy m (lt_of_lt_of_le hm (hM_ge n)) i (lt_of_lt_of_le hi (hM_ge n))
  let idx : ℕ → ℕ := maxLeIdx M
  have hidx_le : ∀ len : ℕ, M 0 ≤ len → M (idx len) ≤ len := fun len hlen ↦ by
    simp only [idx, maxLeIdx, hlen, ↓reduceDIte]
    exact (Finset.mem_filter.mp
      (Finset.max'_mem ((Finset.range (len + 1)).filter fun j ↦ M j ≤ len) _)).2
  have hidx_ge : ∀ {len K : ℕ}, M K ≤ len → K ≤ idx len := fun {len K} hK ↦ by
    have hM0 : M 0 ≤ len := le_trans (hM_strict.monotone (Nat.zero_le K)) hK
    simp only [idx, maxLeIdx, hM0, ↓reduceDIte]
    refine Finset.le_max' _ K (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hK⟩)
    have hKle : K ≤ M K := hM_strict.id_le K
    omega
  obtain ⟨E, F, hE_idem, hF_var, hF_subst⟩ := exists_carlson_ultrafilters
  let fTilde : LaverWord → unitInterval := fun u ↦ f (idx u.val.length) (wordToPoint u.val)
  let limVal : List LaverLetter → unitInterval := fun u ↦
    Ultrafilter.extend (fun x : LaverWord ↦
      fTilde ⟨u ++ x.val, List.append_ne_nil_of_right_ne_nil u x.property⟩) E
  have hmem_fTilde : ∀ (u : List LaverLetter) (ε : ℝ), 0 < ε →
      {x : LaverWord |
        dist (fTilde ⟨u ++ x.val, List.append_ne_nil_of_right_ne_nil u x.property⟩ : ℝ)
          (limVal u : ℝ) < ε} ∈ E := by
    intro u ε hε
    have htend : ↑(E.map fun x : LaverWord ↦
        fTilde ⟨u ++ x.val, List.append_ne_nil_of_right_ne_nil u x.property⟩) ≤ 𝓝 (limVal u) :=
      ultrafilter_extend_eq_iff.mp rfl
    have hball : (Subtype.val ⁻¹' Metric.ball (limVal u : ℝ) ε) ∈ 𝓝 (limVal u) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    exact htend hball
  have hmem_limVal : ∀ (u : List LaverLetter) (ε : ℝ), 0 < ε →
      {y : LaverWord | dist (limVal (u ++ y.val) : ℝ) (limVal u : ℝ) < ε} ∈ E := by
    intro u ε hε
    have hS : {z : LaverWord |
        dist (fTilde ⟨u ++ z.val, List.append_ne_nil_of_right_ne_nil u z.property⟩ : ℝ)
          (limVal u : ℝ) < ε / 2} ∈ E := hmem_fTilde u (ε / 2) (half_pos hε)
    have hmul : {y : LaverWord | {x : LaverWord |
        dist (fTilde ⟨u ++ (y.val ++ x.val),
          List.append_ne_nil_of_right_ne_nil u
            (List.append_ne_nil_of_left_ne_nil y.property x.val)⟩ : ℝ)
          (limVal u : ℝ) < ε / 2} ∈ E} ∈ E := by
      have hEE : {z : LaverWord |
          dist (fTilde ⟨u ++ z.val, List.append_ne_nil_of_right_ne_nil u z.property⟩ : ℝ)
            (limVal u : ℝ) < ε / 2} ∈ E * E := by
        rwa [hE_idem]
      exact hEE
    filter_upwards [hmul] with y hy
    have hy2 := hmem_fTilde (u ++ y.val) (ε / 2) (half_pos hε)
    have hinter : ({x : LaverWord |
        dist (fTilde ⟨u ++ (y.val ++ x.val),
          List.append_ne_nil_of_right_ne_nil u
            (List.append_ne_nil_of_left_ne_nil y.property x.val)⟩ : ℝ)
          (limVal u : ℝ) < ε / 2} ∩
        {x : LaverWord |
        dist (fTilde ⟨(u ++ y.val) ++ x.val,
          List.append_ne_nil_of_right_ne_nil (u ++ y.val) x.property⟩ : ℝ)
          (limVal (u ++ y.val) : ℝ) < ε / 2}) ∈ E := E.inter_sets hy hy2
    obtain ⟨x, hx1, hx2⟩ := E.nonempty_of_mem hinter
    have heq : (⟨u ++ (y.val ++ x.val),
        List.append_ne_nil_of_right_ne_nil u
          (List.append_ne_nil_of_left_ne_nil y.property x.val)⟩ :
        LaverWord) =
      ⟨(u ++ y.val) ++ x.val, List.append_ne_nil_of_right_ne_nil (u ++ y.val) x.property⟩ :=
      Subtype.ext (List.append_assoc u y.val x.val).symm
    change dist (fTilde ⟨u ++ (y.val ++ x.val), _⟩ : ℝ) (limVal u : ℝ) < ε / 2 at hx1
    rw [heq] at hx1
    let wxy : LaverWord :=
        ⟨(u ++ y.val) ++ x.val, List.append_ne_nil_of_right_ne_nil (u ++ y.val) x.property⟩
    calc dist (limVal (u ++ y.val) : ℝ) (limVal u : ℝ)
        ≤ dist (limVal (u ++ y.val) : ℝ) (fTilde wxy : ℝ) +
          dist (fTilde wxy : ℝ) (limVal u : ℝ) := dist_triangle _ _ _
      _ = dist (fTilde wxy : ℝ) (limVal (u ++ y.val) : ℝ) +
          dist (fTilde wxy : ℝ) (limVal u : ℝ) := by rw [dist_comm (limVal (u ++ y.val) : ℝ)]
      _ < ε / 2 + ε / 2 := add_lt_add hx2 hx1
      _ = ε := add_halves ε
  have hnext : ∀ ws : List LaverSymWord, ∃ w : LaverSymWord,
      isVarWord w ∧
      ∀ a ∈ Finset.powerset (Finset.range (ws.length + 1)),
        ∀ u ∈ laverPrefixes ws,
          dist (fTilde ⟨u ++ (substWord a w).val,
            List.append_ne_nil_of_right_ne_nil u (substWord a w).property⟩ : ℝ) (limVal u : ℝ) <
            (1 / 2 : ℝ) ^ ws.length ∧
          dist (limVal (u ++ (substWord a w).val) : ℝ) (limVal u : ℝ) <
            (1 / 2 : ℝ) ^ ws.length := by
    intro ws
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ ws.length := by positivity
    let B : Set LaverWord :=
      ⋂ u ∈ laverPrefixes ws,
        ({x : LaverWord |
          dist (fTilde ⟨u ++ x.val, List.append_ne_nil_of_right_ne_nil u x.property⟩ : ℝ)
            (limVal u : ℝ) < (1 / 2 : ℝ) ^ ws.length} ∩
         {y : LaverWord | dist (limVal (u ++ y.val) : ℝ) (limVal u : ℝ) <
            (1 / 2 : ℝ) ^ ws.length})
    have hB : B ∈ E := (Filter.biInter_finset_mem (laverPrefixes ws)).mpr fun u _ ↦
      E.inter_sets (hmem_fTilde u _ hpow_pos) (hmem_limVal u _ hpow_pos)
    let C : Set LaverSymWord :=
      {w | isVarWord w} ∩
      ⋂ a ∈ Finset.powerset (Finset.range (ws.length + 1)), substWord a ⁻¹' B
    have hC : C ∈ F := F.inter_sets hF_var <|
      (Filter.biInter_finset_mem _).mpr fun a _ ↦ by
        have hmem : B ∈ F.map (substWord a) := by rwa [hF_subst a]
        exact Ultrafilter.mem_map.mp hmem
    obtain ⟨w, hw_var, hw_B⟩ := F.nonempty_of_mem hC
    refine ⟨w, hw_var, fun a ha u hu ↦ ?_⟩
    have := Set.mem_iInter₂.mp hw_B a ha
    exact Set.mem_iInter₂.mp this u hu
  let wsSeq : ℕ → List LaverSymWord :=
    Nat.rec (motive := fun _ ↦ List LaverSymWord) [] fun _ ws ↦ (hnext ws).choose :: ws
  have hwsSeq_len : ∀ r : ℕ, (wsSeq r).length = r := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      change ((hnext (wsSeq r)).choose :: wsSeq r).length = r + 1
      simp [ih]
  let w : ℕ → LaverSymWord := fun r ↦ (hnext (wsSeq r)).choose
  have hw_var : ∀ r : ℕ, isVarWord (w r) := fun r ↦ (hnext (wsSeq r)).choose_spec.1
  have huSeq_mem : ∀ (z : ℕ → (ℕ → Bool)) (r : ℕ),
      laverUSeq w z r ∈ laverPrefixes (wsSeq r) := by
    intro z r
    induction r with
    | zero => simp [laverUSeq, wsSeq, laverPrefixes]
    | succ r ih =>
      change laverUSeq w z r ++ (substWord (laverASeq z r) (w r)).val ∈
        laverPrefixes (w r :: wsSeq r)
      simp only [laverPrefixes, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨laverUSeq w z r, ih, laverASeq z r, ?_, rfl⟩
      rw [hwsSeq_len r, Finset.mem_powerset]
      exact Finset.filter_subset _ _
  have hstep_bound : ∀ (z : ℕ → (ℕ → Bool)) (r : ℕ),
      dist (fTilde ⟨laverUSeq w z (r + 1),
          by rw [← List.length_pos_iff, length_laverUSeq]; exact strictMono_blockStart w r.succ_pos⟩
          : ℝ) (limVal (laverUSeq w z r) : ℝ) < (1 / 2 : ℝ) ^ r ∧
      dist (limVal (laverUSeq w z (r + 1)) : ℝ) (limVal (laverUSeq w z r) : ℝ) <
        (1 / 2 : ℝ) ^ r := by
    intro z r
    have hspec := (hnext (wsSeq r)).choose_spec.2 (laverASeq z r)
      (by rw [hwsSeq_len r, Finset.mem_powerset]; exact Finset.filter_subset _ _)
      (laverUSeq w z r) (huSeq_mem z r)
    have hpow : (1 / 2 : ℝ) ^ (wsSeq r).length = (1 / 2 : ℝ) ^ r :=
      congrArg ((1 / 2 : ℝ) ^ ·) (hwsSeq_len r)
    exact ⟨hpow ▸ hspec.1, hpow ▸ hspec.2⟩
  have hg_exists : ∀ z : ℕ → (ℕ → Bool), ∃ c : unitInterval,
      Tendsto (fun r ↦ (limVal (laverUSeq w z r) : ℝ)) atTop (𝓝 (c : ℝ)) ∧
      ∀ r : ℕ, dist (limVal (laverUSeq w z r) : ℝ) (c : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ r := by
    intro z
    have hstep : ∀ r : ℕ,
        dist (limVal (laverUSeq w z r) : ℝ) (limVal (laverUSeq w z (r + 1)) : ℝ) ≤
          (2 : ℝ) / 2 / 2 ^ r := fun r ↦ by
      rw [dist_comm]
      calc dist (limVal (laverUSeq w z (r + 1)) : ℝ) (limVal (laverUSeq w z r) : ℝ)
          ≤ (1 / 2 : ℝ) ^ r := (hstep_bound z r).2.le
        _ = (2 : ℝ) / 2 / 2 ^ r := by simp [one_div, inv_pow]
    have hcauchy : CauchySeq (fun r ↦ (limVal (laverUSeq w z r) : ℝ)) :=
      cauchySeq_of_le_geometric_two hstep
    obtain ⟨cR, hcR⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hc0 : 0 ≤ cR := ge_of_tendsto' hcR fun r ↦ (limVal (laverUSeq w z r)).property.1
    have hc1 : cR ≤ 1 := le_of_tendsto' hcR fun r ↦ (limVal (laverUSeq w z r)).property.2
    refine ⟨⟨cR, hc0, hc1⟩, hcR, fun r ↦ ?_⟩
    have hle := dist_le_of_le_geometric_two_of_tendsto hstep hcR r
    calc dist (limVal (laverUSeq w z r) : ℝ) cR
        ≤ 2 / 2 ^ r := hle
      _ = 2 * (1 / 2 : ℝ) ^ r := by simp [div_eq_mul_inv, inv_pow]
  choose g hg_tend hg_dist using hg_exists
  have hnext_r : ∀ K : ℕ, ∃ r : ℕ, M K ≤ blockStart w (r + 1) := fun K ↦
    ⟨M K, le_trans ((strictMono_blockStart w).id_le (M K))
      ((strictMono_blockStart w).monotone (Nat.le_succ _))⟩
  let rSeq : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (hnext_r 0).choose fun _ prev ↦
    max (prev + 1) (hnext_r (idx (blockStart w (prev + 1)) + 1)).choose
  have hrSeq_strict : StrictMono rSeq := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hrSeq_M0 : ∀ k : ℕ, M 0 ≤ blockStart w (rSeq k + 1) := fun k ↦
    le_trans (hnext_r 0).choose_spec
      ((strictMono_blockStart w).monotone
        (Nat.succ_le_succ (hrSeq_strict.monotone (Nat.zero_le k))))
  have hN_strict : StrictMono (fun k ↦ idx (blockStart w (rSeq k + 1))) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      have hge : M (idx (blockStart w (rSeq k + 1)) + 1) ≤ blockStart w (rSeq (k + 1) + 1) :=
        le_trans (hnext_r (idx (blockStart w (rSeq k + 1)) + 1)).choose_spec
          ((strictMono_blockStart w).monotone (Nat.succ_le_succ (le_max_right _ _)))
      exact Nat.lt_of_succ_le (hidx_ge hge)
  let N : _root_.Descriptive.InfSubNat :=
    _root_.Descriptive.InfSubNat.ofStrictMono (fun k ↦ idx (blockStart w (rSeq k + 1))) hN_strict
  have hunif : TendstoUniformly (fun k z ↦ (f (N.enum k) (fun m ↦ laverEmb w m (z m)) : ℝ))
      (fun z ↦ (g z : ℝ)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htend0 : Tendsto (fun k : ℕ ↦ 3 * (1 / 2 : ℝ) ^ (rSeq k) + 1 / ((N.enum k : ℝ) + 1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 3 * (1 / 2 : ℝ) ^ (rSeq k)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1) |>.comp hrSeq_strict.tendsto_atTop).const_mul 3
      have h2 : Tendsto (fun k : ℕ ↦ 1 / ((N.enum k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp N.strictMono_enum.tendsto_atTop
      simpa using h1.add h2
    filter_upwards [htend0.eventually (Iio_mem_nhds hε)] with k hk z
    have hNk : N.enum k = idx (blockStart w (rSeq k + 1)) :=
      congrFun (_root_.Descriptive.InfSubNat.enum_ofStrictMono _ hN_strict) k
    have hM_le : M (N.enum k) ≤ blockStart w (rSeq k + 1) := by
      rw [hNk]
      exact hidx_le _ (hrSeq_M0 k)
    let uk : LaverWord := ⟨laverUSeq w z (rSeq k + 1), by
      rw [← List.length_pos_iff, length_laverUSeq]
      exact strictMono_blockStart w (rSeq k).succ_pos⟩
    have hdist_f : dist (f (N.enum k) (fun m ↦ laverEmb w m (z m)) : ℝ)
        (fTilde uk : ℝ) < 1 / ((N.enum k : ℝ) + 1) := by
      have hidx_eq : idx (laverUSeq w z (rSeq k + 1)).length = N.enum k := by
        rw [length_laverUSeq, hNk]
      dsimp only [fTilde, uk]
      rw [hidx_eq]
      exact hM_mod (N.enum k) _ _ fun m _ i hi ↦
        laverEmb_eq_wordToPoint w z (rSeq k + 1) m i (lt_of_lt_of_le hi hM_le)
    have hdist_step := (hstep_bound z (rSeq k)).1
    have hdist_g := hg_dist z (rSeq k)
    rw [dist_comm]
    calc dist (f (N.enum k) (fun m ↦ laverEmb w m (z m)) : ℝ) (g z : ℝ)
        ≤ dist (f (N.enum k) (fun m ↦ laverEmb w m (z m)) : ℝ) (fTilde uk : ℝ) +
          dist (fTilde uk : ℝ) (g z : ℝ) := dist_triangle _ _ _
      _ ≤ dist (f (N.enum k) (fun m ↦ laverEmb w m (z m)) : ℝ) (fTilde uk : ℝ) +
          (dist (fTilde uk : ℝ) (limVal (laverUSeq w z (rSeq k)) : ℝ) +
           dist (limVal (laverUSeq w z (rSeq k)) : ℝ) (g z : ℝ)) := by
          gcongr; exact dist_triangle _ _ _
      _ < 1 / ((N.enum k : ℝ) + 1) + ((1 / 2 : ℝ) ^ rSeq k + 2 * (1 / 2 : ℝ) ^ rSeq k) := by
          linarith
      _ = 3 * (1 / 2 : ℝ) ^ rSeq k + 1 / ((N.enum k : ℝ) + 1) := by ring
      _ < ε := hk
  have hg_cont : Continuous g := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine hunif.continuous (Filter.Eventually.of_forall fun k ↦ ?_).frequently
    have hΦ : Continuous (fun z : ℕ → (ℕ → Bool) ↦ fun m ↦ laverEmb w m (z m)) :=
      continuous_pi fun m ↦ (continuous_laverEmb w m).comp (continuous_apply m)
    exact continuous_subtypeVal.comp ((hf (N.enum k)).comp hΦ)
  exact ⟨N, laverEmb w, g, fun m ↦ ⟨continuous_laverEmb w m, injective_laverEmb w hw_var m⟩,
    hg_cont, hunif⟩

end CarlsonUltrafilters

end PaperLib.SetTheory.Descriptive

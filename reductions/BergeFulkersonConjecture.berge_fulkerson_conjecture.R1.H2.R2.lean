import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1

/-!
# Completing a five-matching cover using Petersen graphs

Mazzuoccolo proved the equivalence of the Berge and Fulkerson conjectures
(Journal of Graph Theory 68 (2011), 125–128, DOI 10.1002/jgt.20545).
Replacing an edge by the Petersen graph cut at a spoke restricts the number
of times a five-matching cover can use that edge. The two hypotheses separate
Berge's conjecture from the graph construction. The proof classifies the six
local matching patterns and constructs the sixth perfect matching from the
edges covered once.
-/

open Finset SimpleGraph BergeFulkersonConjecture
open scoped Classical

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2


private theorem vertex_counts {V : Type*} [DecidableEq V] {s : Finset V} (hs : s.card = 3)
    (f : V → ℕ) (h : ∑ w ∈ s, f w = 5) (cap : ∀ w ∈ s, f w ≤ 2) :
    (∀ w ∈ s, 0 < f w) ∧ ∃! w, w ∈ s ∧ f w = 1 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hs
  simp [hab,hac,hbc] at h
  have ha := cap a (by simp)
  have hb := cap b (by simp)
  have hc := cap c (by simp)
  have cases : (f a = 1 ∧ f b = 2 ∧ f c = 2) ∨
      (f a = 2 ∧ f b = 1 ∧ f c = 2) ∨ (f a = 2 ∧ f b = 2 ∧ f c = 1) := by omega
  constructor
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> omega
  rcases cases with ⟨ha',hb',hc'⟩ | ⟨ha',hb',hc'⟩ | ⟨ha',hb',hc'⟩
  all_goals first | use a; constructor; exact ⟨by simp,ha'⟩ | use b; constructor; exact ⟨by simp,hb'⟩ | use c; constructor; exact ⟨by simp,hc'⟩
  all_goals
    rintro w ⟨hw,hval⟩
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> first | rfl | omega

private theorem count_sum {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ i, if p i then 1 else 0 := by simp

private theorem complete {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : IsCubic G) (M : Fin 5 → G.Subgraph)
    (hM : ∀ i, (M i).IsPerfectMatching)
    (cap : ∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2) :
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N := by
  classical
  let f (e : Sym2 V) := (univ.filter fun i => e ∈ (M i).edgeSet).card
  have total (v : V) : ∑ w ∈ G.neighborFinset v, f s(v,w) = 5 := by
    have hi (i : Fin 5) : (∑ w ∈ G.neighborFinset v, if s(v,w) ∈ (M i).edgeSet then 1 else 0) = 1 := by
      obtain ⟨a,ha,hu⟩ := Subgraph.isPerfectMatching_iff.mp (hM i) v
      have mem (w : V) : s(v,w) ∈ (M i).edgeSet ↔ w = a :=
        ⟨hu w, fun h => h ▸ ha⟩
      have hna := (G.mem_neighborFinset v a).mpr ((M i).adj_sub ha)
      simp only [mem, sum_ite_eq', if_pos hna]
    simp only [f, count_sum]
    rw [sum_comm]
    calc _ = ∑ _i : Fin 5, (1 : ℕ) := sum_congr rfl fun i _ => hi i
         _ = 5 := by decide
  have localCounts (v : V) := vertex_counts ((G.card_neighborFinset_eq_degree v).trans (hc v))
    (fun w => f s(v,w)) (total v) (fun w hw => cap s(v,w) ((G.mem_neighborFinset v w).mp hw))
  let S : G.Subgraph := { verts := Set.univ
                          Adj := fun v w => G.Adj v w ∧ f s(v,w) = 1
                          adj_sub := fun h => h.1
                          edge_vert := fun _ => Set.mem_univ _
                          symm := ⟨fun v w h => ⟨h.1.symm, (Sym2.eq_swap ▸ h.2)⟩⟩ }
  have hs : S.IsPerfectMatching := by
    apply Subgraph.isPerfectMatching_iff.mpr
    intro v
    simpa only [mem_neighborFinset, S] using (localCounts v).2
  refine ⟨Fin.cons S M, (Fin.cases hs hM), ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ v w =>
    change G.Adj v w at he
    have hpos := (localCounts v).1 w ((G.mem_neighborFinset v w).mpr he)
    have hcap := cap s(v,w) he
    change f s(v,w) ≤ 2 at hcap
    rw [count_sum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← count_sum]
    by_cases one : f s(v,w) = 1
    · have inside : s(v,w) ∈ S.edgeSet := ⟨he,one⟩
      rw [if_pos inside]
      change 1 + f s(v,w) = 2
      omega
    · have outside : s(v,w) ∉ S.edgeSet := fun h => one h.2
      rw [if_neg outside,zero_add]
      change f s(v,w) = 2
      omega


set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Five coverings of the fifteen Petersen positions use the distinguished spoke at most twice. -/
private theorem petersen_cap (sp out inn : Fin 5 → Finset (Fin 5))
    (ho : ∀ j i, (if i ∈ (sp j) then 1 else 0) + (if i ∈ (out j) then 1 else 0) + (if i-1 ∈ (out j) then 1 else 0) = 1)
    (hi : ∀ j i, (if i ∈ (sp j) then 1 else 0) + (if i ∈ (inn j) then 1 else 0) + (if i-2 ∈ (inn j) then 1 else 0) = 1)
    (hs : ∀ i, ∃ j, i ∈ sp j) (hu : ∀ i, ∃ j, i ∈ out j) (hv : ∀ i, ∃ j, i ∈ inn j) :
    (univ.filter fun j => (0 : Fin 5) ∈ sp j).card ≤ 2 := by
  let free (d : Fin 5) (m : Finset (Fin 5)) := univ.filter fun i => i ∉ m ∧ i-d ∉ m
  let choices (d : Fin 5) := (univ : Finset (Finset (Fin 5))).filter fun m =>
    ∀ i ∈ m, i-d ∉ m
  have half (d : Fin 5) (s m : Finset (Fin 5))
      (h : ∀ i, (if i ∈ s then 1 else 0) + (if i ∈ m then 1 else 0) + (if i-d ∈ m then 1 else 0) = 1) :
      s = free d m ∧ m ∈ choices d := by
    constructor
    · ext i
      simp only [free, mem_filter, mem_univ, true_and]
      have hr := h i
      by_cases hs : i ∈ s <;> by_cases hm : i ∈ m <;> by_cases hp : i-d ∈ m <;> simp_all
    · apply mem_filter.mpr
      refine ⟨mem_univ _, fun i hm hp => ?_⟩
      have hr := h i
      by_cases hs : i ∈ s <;> simp_all
  let patterns : Finset (Finset (Fin 5) × Finset (Fin 5) × Finset (Fin 5)) :=
    {({0,1,2,3,4}, ∅, ∅),
      ({0}, {1,3}, {1,2}),
      ({1}, {2,4}, {2,3}),
      ({2}, {0,3}, {3,4}),
      ({3}, {1,4}, {0,4}),
      ({4}, {0,2}, {0,1})}
  have classify : ∀ a ∈ choices 1, ∀ b ∈ choices 2, free 1 a = free 2 b →
      (free 1 a,a,b) ∈ patterns := by decide +kernel
  let f (j : Fin 5) := (sp j, out j, inn j)
  let A := univ.image f
  have sub : A ⊆ patterns := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨hs',ha⟩ := half 1 _ _ (ho j)
    obtain ⟨ht',hb⟩ := half 2 _ _ (hi j)
    change (sp j,out j,inn j) ∈ patterns
    rw [hs']
    exact classify _ ha _ hb (hs'.symm.trans ht')
  let covers (t : Finset (Finset (Fin 5) × Finset (Fin 5) × Finset (Fin 5))) :=
    ∀ i : Fin 5, 0 < (t.filter (fun a => i ∈ a.1)).card ∧
      0 < (t.filter (fun a => i ∈ a.2.1)).card ∧ 0 < (t.filter (fun a => i ∈ a.2.2)).card
  have empty : (patterns.powerset.filter fun t => covers t ∧ t.card < 5) = ∅ := by
    decide +kernel
  have covA : covers A := by
    intro i
    obtain ⟨j,hj⟩ := hs i
    obtain ⟨k,hk⟩ := hu i
    obtain ⟨l,hl⟩ := hv i
    refine ⟨card_pos.mpr ?_,card_pos.mpr ?_,card_pos.mpr ?_⟩
    · exact ⟨f j,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hj⟩⟩
    · exact ⟨f k,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hk⟩⟩
    · exact ⟨f l,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hl⟩⟩
  have five : 5 ≤ A.card := by
    by_contra! bad
    have h : A ∈ (patterns.powerset.filter fun t => covers t ∧ t.card < 5) :=
      mem_filter.mpr ⟨mem_powerset.mpr sub, covA, bad⟩
    rw [empty] at h
    exact notMem_empty _ h
  have inj : Function.Injective f := by
    rw [← Set.injOn_univ, ← Finset.coe_univ, ← Finset.card_image_iff]
    apply le_antisymm (card_image_le)
    simpa [A] using five
  let selected := univ.filter fun j => (0 : Fin 5) ∈ sp j
  have keep : selected.image f ⊆ patterns.filter (fun t => (0 : Fin 5) ∈ t.1) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨sub (mem_image_of_mem _ (mem_univ j)), (mem_filter.mp hj).2⟩
  have card : (patterns.filter fun t => (0 : Fin 5) ∈ t.1).card = 2 := by decide
  calc selected.card = (selected.image f).card := (card_image_of_injective _ inj).symm
       _ ≤ _ := card_le_card keep
       _ = 2 := card

/-- Berge's five-cover conjecture on finite labelled graphs. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)), IsCubic H → H.IsBridgeless →
    ∃ Q : Fin 5 → H.Subgraph, (∀ j, (Q j).IsPerfectMatching) ∧
      ∀ a ∈ H.edgeSet, ∃ j, a ∈ (Q j).edgeSet

/-- The Petersen replacement construction for a cubic bridgeless graph.
A perfect matching restricts at each replaced edge to a perfect matching
of the Petersen graph. The distinguished spoke records use of the original
edge. The outer rim has step one and the inner star has step two. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless →
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), IsCubic H ∧ H.IsBridgeless ∧
      ∃ project : H.Subgraph → G.Subgraph,
        (∀ Q, Q.IsPerfectMatching → (project Q).IsPerfectMatching) ∧
        ∀ e ∈ G.edgeSet, ∃ sp out inn : Fin 5 → H.edgeSet,
          ∀ Q : H.Subgraph, Q.IsPerfectMatching →
            (e ∈ (project Q).edgeSet ↔ (sp 0).val ∈ Q.edgeSet) ∧
            ∀ i : Fin 5,
              ((if (sp i).val ∈ Q.edgeSet then 1 else 0) +
                (if (out i).val ∈ Q.edgeSet then 1 else 0) +
                (if (out (i-1)).val ∈ Q.edgeSet then 1 else 0) = 1) ∧
              ((if (sp i).val ∈ Q.edgeSet then 1 else 0) +
                (if (inn i).val ∈ Q.edgeSet then 1 else 0) +
                (if (inn (i-2)).val ∈ Q.edgeSet then 1 else 0) = 1)

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1.H2 := by
  intro berge expansion V _ _ G _ cubic bridgeless _
  obtain ⟨n,H,regular,bridges,project,perfect,gadgets⟩ := expansion G cubic bridgeless
  obtain ⟨Q,hQ,cover⟩ := berge n H regular bridges
  apply complete G cubic (fun j => project (Q j)) fun j => perfect _ (hQ j)
  intro e he
  obtain ⟨sp,out,inn,rule⟩ := gadgets e he
  let localSet (edges : Fin 5 → H.edgeSet) (j : Fin 5) :=
    univ.filter fun i => (edges i).val ∈ (Q j).edgeSet
  have coverSet (edges : Fin 5 → H.edgeSet) (i : Fin 5) : ∃ j, i ∈ localSet edges j := by
    obtain ⟨j,hj⟩ := cover _ (edges i).property
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have bound := petersen_cap (localSet sp) (localSet out) (localSet inn)
    (fun j i => by simpa only [localSet, mem_filter, mem_univ, true_and] using ((rule _ (hQ j)).2 i).1)
    (fun j i => by simpa only [localSet, mem_filter, mem_univ, true_and] using ((rule _ (hQ j)).2 i).2)
    (coverSet sp) (coverSet out) (coverSet inn)
  have eq : (univ.filter fun j => e ∈ (project (Q j)).edgeSet) =
      (univ.filter fun j => 0 ∈ localSet sp j) := by
    ext j
    simpa only [localSet, mem_filter, mem_univ, true_and] using (rule _ (hQ j)).1
  exact eq ▸ bound

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2

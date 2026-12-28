import SungmaWrite.Protocol

/-!
# Cases

The note's three writers as a run, and, for each rule of `Rules`, a run of the protocol
without it that goes wrong.
-/

namespace SungmaWrite

/-- A write is stored at or before the latest revision: P6 fails. -/
def Unsafe (r : Rules) : Prop :=
  ∃ s s' w, Reachable r s ∧ Step r s s' ∧ w ∈ s'.stored ∧ w ∉ s.stored ∧ w.rev ≤ s.latest

/-- The latest revision goes down. -/
def GoesDown (r : Rules) : Prop := ∃ s s', Reachable r s ∧ Step r s s' ∧ s'.latest < s.latest

theorem safe : ¬ Unsafe .all := fun ⟨_, _, _, h, st, new, unstored, early⟩ =>
  unstored (no_store_at_or_before_latest h st new early)

/-- Process `p` joins as writer `i`, reading `e` and so with first number `n`. -/
local macro "join_writer" h:ident p:num i:num e:num n:num : tactic => `(tactic|
  (have $h:ident := ($h).step (.askJoin $p $i $e (by decide) (by decide))
   have $h:ident := ($h).step (.join $p $i $n (by decide) (by decide) (by decide))
   have $h:ident := ($h).step (.learnJoined $p $i $n (by decide) (by decide))))

/-- Process 0 joins as writer 1 at 101 and stamps a write 110. -/
local macro "join_and_stamp" h:ident : tactic => `(tactic|
  (join_writer $h 0 1 101 100
   have $h:ident := ($h).step (.stamp 0 1 0 110 (by decide) (by decide) (by decide))))

/-- Two processes ask for id 1. The store takes one's request, and both take the id
as theirs. -/
theorem unsafe_if_an_id_is_asked_for_twice : Unsafe { idsUnique := false } := by
  have h := Reachable.init (r := { idsUnique := false }) 101 0 (by decide)
  have h := h.step (.askJoin 0 1 101 (by decide) (by decide))
  have h := h.step (.askJoin 1 1 101 (by decide) (by decide))
  have h := h.step (.join 0 1 100 (by decide) (by decide) (by decide))
  have h := h.step (.learnJoined 0 1 100 (by decide) (by decide))
  have h := h.step (.learnJoined 1 1 100 (by decide) (by decide))
  have h := h.step (.stamp 1 1 0 110 (by decide) (by decide) (by decide))
  have h := h.step (.tick 121 (by decide))
  have h := h.step (.readClock 0 121 (by decide))
  have h := h.step (.readUnder 0)
  have h := h.step (.publish 0 1 120 121 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have h := h.step (.raiseReadClock 0 121 (by decide))
  have h := h.step (.raiseReadList 0)
  have h := h.step (.askRaise 0 120 121 [1] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.raise 120 (by decide) (by decide) (by decide))
  have h := h.step (.send 1 1 ⟨0, 1, 110⟩ (by decide) (by decide) (by decide) (by decide))
  exact ⟨_, _, ⟨0, 1, 110⟩, h, .store ⟨0, 1, 110⟩ 1 (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

/-- A request to join is acted on a second time, after the writer was removed. -/
theorem unsafe_if_removal_is_not_for_good : Unsafe { removalForGood := false } := by
  have h := Reachable.init (r := { removalForGood := false }) 101 0 (by decide)
  join_and_stamp h
  have h := h.step (.remove 1)
  have h := h.step (.tick 121 (by decide))
  have h := h.step (.raiseReadClock 0 121 (by decide))
  have h := h.step (.raiseReadList 0)
  have h := h.step (.askRaise 0 120 121 [] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.raise 120 (by decide) (by decide) (by decide))
  have h := h.step (.join 0 1 100 (by decide) (by decide) (by decide))
  have h := h.step (.send 0 1 ⟨0, 1, 110⟩ (by decide) (by decide) (by decide) (by decide))
  exact ⟨_, _, ⟨0, 1, 110⟩, h, .store ⟨0, 1, 110⟩ 1 (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

/-- A writer joins and stamps between the raiser's read of the list and of the clock. -/
theorem unsafe_if_raiser_reads_the_list_first : Unsafe { raiserClockFirst := false } := by
  have h := Reachable.init (r := { raiserClockFirst := false }) 101 0 (by decide)
  have h := h.step (.raiseReadList 1)
  join_and_stamp h
  have h := h.step (.tick 121 (by decide))
  have h := h.step (.raiseReadClock 1 121 (by decide))
  have h := h.step (.askRaise 1 120 121 [] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.raise 120 (by decide) (by decide) (by decide))
  have h := h.step (.send 0 1 ⟨0, 1, 110⟩ (by decide) (by decide) (by decide) (by decide))
  exact ⟨_, _, ⟨0, 1, 110⟩, h, .store ⟨0, 1, 110⟩ 1 (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

/-- A write is stamped 110 between the writer's read of its empty list and of a clock
at 115, which gives 114. -/
theorem unsafe_if_writer_reads_its_list_first : Unsafe { writerClockFirst := false } := by
  have h := Reachable.init (r := { writerClockFirst := false }) 101 0 (by decide)
  join_writer h 0 1 101 100
  have h := h.step (.readUnder 0)
  have h := h.step (.stamp 0 1 0 110 (by decide) (by decide) (by decide))
  have h := h.step (.tick 115 (by decide))
  have h := h.step (.readClock 0 115 (by decide))
  have h := h.step (.publish 0 1 114 115 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have h := h.step (.raiseReadClock 0 115 (by decide))
  have h := h.step (.raiseReadList 0)
  have h := h.step (.askRaise 0 114 115 [1] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.raise 114 (by decide) (by decide) (by decide))
  have h := h.step (.send 0 1 ⟨0, 1, 110⟩ (by decide) (by decide) (by decide) (by decide))
  exact ⟨_, _, ⟨0, 1, 110⟩, h, .store ⟨0, 1, 110⟩ 1 (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

/-- A writer is removed, joins again, and sends the write under its new id. -/
theorem unsafe_if_a_write_takes_the_new_id : Unsafe { keepsStampedId := false } := by
  have h := Reachable.init (r := { keepsStampedId := false }) 101 0 (by decide)
  join_and_stamp h
  have h := h.step (.remove 1)
  have h := h.step (.tick 120 (by decide))
  join_writer h 0 2 120 119
  have h := h.step (.raiseReadClock 0 120 (by decide))
  have h := h.step (.raiseReadList 0)
  have h := h.step (.askRaise 0 119 120 [2] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.raise 119 (by decide) (by decide) (by decide))
  have h := h.step (.send 0 2 ⟨0, 1, 110⟩ (by decide) (by decide) (by decide) (by decide))
  exact ⟨_, _, ⟨0, 1, 110⟩, h, .store ⟨0, 1, 110⟩ 2 (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

/-- The list is checked when the write is sent, and the writer is removed before the
write is stored. -/
theorem unsafe_if_the_list_is_checked_earlier : Unsafe { checkInStore := false } := by
  have h := Reachable.init (r := { checkInStore := false }) 101 0 (by decide)
  join_and_stamp h
  have h := h.step (.send 0 1 ⟨0, 1, 110⟩ (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.remove 1)
  have h := h.step (.tick 121 (by decide))
  have h := h.step (.raiseReadClock 0 121 (by decide))
  have h := h.step (.raiseReadList 0)
  have h := h.step (.askRaise 0 120 121 [] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.raise 120 (by decide) (by decide) (by decide))
  exact ⟨_, _, ⟨0, 1, 110⟩, h, .store ⟨0, 1, 110⟩ 1 (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

/-- A try is refused for a conflict, the writer takes the write off its list, and a
second copy of that try is stored. -/
theorem unsafe_if_a_passing_refusal_settles : Unsafe { passingSettlesNothing := false } := by
  have h := Reachable.init (r := { passingSettlesNothing := false }) 101 0 (by decide)
  join_and_stamp h
  have h := h.step (.send 0 1 ⟨0, 1, 110⟩ (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.refuseForNow ⟨0, 1, 110⟩ 1 (by decide))
  have h := h.step (.settle 0 ⟨0, 1, 110⟩ (by decide) (by decide))
  have h := h.step (.tick 121 (by decide))
  have h := h.step (.readClock 0 121 (by decide))
  have h := h.step (.readUnder 0)
  have h := h.step (.publish 0 1 120 121 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have h := h.step (.raiseReadClock 0 121 (by decide))
  have h := h.step (.raiseReadList 0)
  have h := h.step (.askRaise 0 120 121 [1] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.raise 120 (by decide) (by decide) (by decide))
  exact ⟨_, _, ⟨0, 1, 110⟩, h, .store ⟨0, 1, 110⟩ 1 (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

/-- Two raises compare before either writes, and the lower one writes last. -/
theorem goes_down_if_a_raise_is_two_steps : GoesDown { raiseAtomic := false } := by
  have h := Reachable.init (r := { raiseAtomic := false }) 101 0 (by decide)
  join_writer h 0 1 101 100
  have h := h.step (.raiseReadClock 0 101 (by decide))
  have h := h.step (.raiseReadList 0)
  have h := h.step (.askRaise 0 100 101 [1] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.tick 121 (by decide))
  have h := h.step (.readClock 0 121 (by decide))
  have h := h.step (.readUnder 0)
  have h := h.step (.publish 0 1 120 121 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have h := h.step (.raiseReadClock 0 121 (by decide))
  have h := h.step (.raiseReadList 0)
  have h := h.step (.askRaise 0 120 121 [1] (by decide) (by decide) (by decide) (by decide))
  have h := h.step (.raiseCompare 100 (by decide) (by decide) (by decide))
  have h := h.step (.raiseCompare 120 (by decide) (by decide) (by decide))
  have h := h.step (.raiseWrite 120 (by decide) (by decide))
  exact ⟨_, _, h, .raiseWrite 100 (by decide) (by decide), by decide⟩

/-- No steps from a reached state, to count more from. -/
private theorem here {r s} (_ : Reachable r s) : Steps r s s := .refl

/-! ## Three writers

A, B and C are processes 0, 1 and 2, with ids 1, 2 and 3. -/

def a110 : Write := ⟨0, 1, 110⟩

def b115 : Write := ⟨1, 2, 115⟩

/-- `n` is the newest closed number of writer `i`. -/
def Newest (s : State) (i : Nat) (n : Int) : Prop :=
  (i, n) ∈ s.numbers ∧ ∀ m ∈ s.numbers, m.1 = i → m.2 ≤ n

/-- A row of the note's table, with the writes under way and stored. -/
structure Row (s : State) (now : Int) (underA underB stored : List Write) (A B C latest : Int) :
    Prop where
  now : s.now = now
  underA : (s.proc 0).under = underA
  underB : (s.proc 1).under = underB
  stored : s.stored = stored
  A : Newest s 1 A
  B : Newest s 2 B
  C : Newest s 3 C
  latest : s.latest = latest

theorem three_writers : ∃ s₁ s₂ s₃ s₄,
    Reachable .all s₁ ∧ Steps .all s₁ s₂ ∧ Steps .all s₂ s₃ ∧ Steps .all s₃ s₄ ∧
    Row s₁ 101 [] [] [] 100 100 100 100 ∧
    Row s₂ 121 [a110] [b115] [] 109 114 120 109 ∧
    Row s₃ 125 [a110] [] [b115] 109 124 124 109 ∧
    Row s₄ 130 [] [] [a110, b115] 129 129 129 129 ∧
    a110 ∈ s₄.acked ∧ b115 ∈ s₄.acked := by
  have h := Reachable.init (r := .all) 101 0 (by decide)
  join_writer h 0 1 101 100
  join_writer h 1 2 101 100
  join_writer h 2 3 101 100
  have h := h.step (.raiseReadClock 2 101 (by decide))
  have h := h.step (.raiseReadList 2)
  have h := h.step (.askRaise 2 100 101 [3, 2, 1] (by decide) (by decide) (by decide) (by decide))
  have h₁ := h.step (.raise 100 (by decide) (by decide) (by decide))
  have t := here h₁
  have t := t.step (.stamp 0 1 0 110 (by decide) (by decide) (by decide))
  have t := t.step (.stamp 1 2 1 115 (by decide) (by decide) (by decide))
  have t := t.step (.tick 121 (by decide))
  have t := t.step (.readClock 0 121 (by decide))
  have t := t.step (.readUnder 0)
  have t := t.step (.publish 0 1 109 121 [a110] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have t := t.step (.readClock 1 121 (by decide))
  have t := t.step (.readUnder 1)
  have t := t.step (.publish 1 2 114 121 [b115] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have t := t.step (.readClock 2 121 (by decide))
  have t := t.step (.readUnder 2)
  have t := t.step (.publish 2 3 120 121 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have t := t.step (.raiseReadClock 2 121 (by decide))
  have t := t.step (.raiseReadList 2)
  have t := t.step (.askRaise 2 109 121 [3, 2, 1] (by decide) (by decide) (by decide) (by decide))
  have t₂ := t.step (.raise 109 (by decide) (by decide) (by decide))
  have u := here (h₁.steps t₂)
  have u := u.step (.tick 125 (by decide))
  have u := u.step (.send 1 2 b115 (by decide) (by decide) (by decide) (by decide))
  have u := u.step (.store b115 2 (by decide) (by decide) (by decide))
  have u := u.step (.settle 1 b115 (by decide) (by decide))
  have u := u.step (.readClock 0 125 (by decide))
  have u := u.step (.readUnder 0)
  have u := u.step (.publish 0 1 109 125 [a110] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have u := u.step (.readClock 1 125 (by decide))
  have u := u.step (.readUnder 1)
  have u := u.step (.publish 1 2 124 125 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have u := u.step (.readClock 2 125 (by decide))
  have u := u.step (.readUnder 2)
  have u₃ := u.step (.publish 2 3 124 125 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have v := here ((h₁.steps t₂).steps u₃)
  have v := v.step (.tick 130 (by decide))
  have v := v.step (.send 0 1 a110 (by decide) (by decide) (by decide) (by decide))
  have v := v.step (.store a110 1 (by decide) (by decide) (by decide))
  have v := v.step (.settle 0 a110 (by decide) (by decide))
  have v := v.step (.readClock 0 130 (by decide))
  have v := v.step (.readUnder 0)
  have v := v.step (.publish 0 1 129 130 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have v := v.step (.readClock 1 130 (by decide))
  have v := v.step (.readUnder 1)
  have v := v.step (.publish 1 2 129 130 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have v := v.step (.readClock 2 130 (by decide))
  have v := v.step (.readUnder 2)
  have v := v.step (.publish 2 3 129 130 [] (by decide) (by decide) (by decide) (by decide)
    (by decide))
  have v := v.step (.raiseReadClock 2 130 (by decide))
  have v := v.step (.raiseReadList 2)
  have v := v.step (.askRaise 2 129 130 [3, 2, 1] (by decide) (by decide) (by decide) (by decide))
  have v := v.step (.raise 129 (by decide) (by decide) (by decide))
  have v := v.step (.ack a110 (by decide) (by decide))
  have v₄ := v.step (.ack b115 (by decide) (by decide))
  refine ⟨_, _, _, _, h₁, t₂, u₃, v₄, ?_, ?_, ?_, ?_, by decide, by decide⟩
  all_goals constructor <;> first | decide | exact ⟨by decide, by decide⟩

/-- A write is stored and acknowledged, and the latest revision passes it, so the
guarantees have something to hold of. -/
theorem a_write_is_stored_acked_and_passed :
    ∃ s w, Reachable .all s ∧ w ∈ s.stored ∧ w ∈ s.acked ∧ w.rev < s.latest := by
  obtain ⟨s₁, s₂, s₃, s₄, h, t, u, v, _, _, _, last, acked, _⟩ := three_writers
  refine ⟨s₄, a110, ((h.steps t).steps u).steps v, ?_, acked, ?_⟩
  · rw [last.stored]; decide
  · rw [last.latest]; decide

end SungmaWrite

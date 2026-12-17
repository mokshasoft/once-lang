{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.CCC.Codegen.RoomChecks where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.StackDepth
import qualified MAlonzo.Code.Once.CCC.Codegen.StackDepthTable
import qualified MAlonzo.Code.Once.CCC.Machine.Footprint
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Spec.Name

-- Once.CCC.Codegen.RoomChecks.entry-frame
d_entry'45'frame_8 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  Integer
d_entry'45'frame_8 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3616 v3 v4
                  -> coe v4
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.RoomChecks.max-entry
d_max'45'entry_12 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer
d_max'45'entry_12 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe d_entry'45'frame_8 (coe v1)) (coe d_max'45'entry_12 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks._⊕ʳ_
d__'8853''691'__18 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658
d__'8853''691'__18 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3668
      (coe
         addInt
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_3664 (coe v0))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_3664 (coe v1)))
      (coe
         addInt
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_3666 (coe v0))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_3666 (coe v1)))
-- Once.CCC.Codegen.RoomChecks.r0
d_r0_24 :: MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658
d_r0_24
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3668
      (coe (0 :: Integer)) (coe (0 :: Integer))
-- Once.CCC.Codegen.RoomChecks.tot
d_tot_26 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658 -> Integer
d_tot_26 v0
  = coe
      addInt
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_3666 (coe v0))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_3664 (coe v0))
-- Once.CCC.Codegen.RoomChecks.cells
d_cells_30 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  Integer
d_cells_30 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3714 v2 v3
           -> coe v3
         _ -> coe v1)
-- Once.CCC.Codegen.RoomChecks.stack-k
d_stack'45'k_34 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Integer
d_stack'45'k_34 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'call_144 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_chk_422 (coe v0)
                (coe v1) (coe v3))
             (coe
                addInt (coe (1 :: Integer))
                (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_dep_396 v0 v3))
             (coe (0 :: Integer))
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'clo_146
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_clo'45'chk_402 v0 v1)
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_clo'45'dep_404
                   (coe v0)))
             (coe (0 :: Integer))
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'sig_148 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_sig'45'chk_406 (coe v0))
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_words'45'of_56
                (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_room_410 (coe v0))
                (coe v3))
             (coe (0 :: Integer))
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'entry_150 v3 v4
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'label_152 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'ret_158
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'start_160 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'none_162
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'top_164
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.spend
d_spend_84 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658
d_spend_84 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3668
      (coe d_cells_30 (coe v2))
      (coe
         d_stack'45'k_34 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v2)))
-- Once.CCC.Codegen.RoomChecks.boundary-k
d_boundary'45'k_92 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_boundary'45'k_92 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'call_144 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'clo_146
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'sig_148 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'entry_150 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'label_152 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'ret_158
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'start_160 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'none_162
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'top_164
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.boundary?
d_boundary'63'_94 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> Bool
d_boundary'63'_94 v0
  = coe
      d_boundary'45'k_92
      (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v0))
-- Once.CCC.Codegen.RoomChecks.stretch
d_stretch_98 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658
d_stretch_98 v0 v1 v2
  = case coe v2 of
      [] -> coe d_r0_24
      (:) v3 v4
        -> coe
             d__'8853''691'__18
             (coe
                d_spend_84 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                   (coe v3))
                (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_boundary'63'_94 (coe v3)) (coe d_r0_24)
                (coe
                   d_stretch_98 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                      (coe v3))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.checks
d_checks_112 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_checks_112 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_boundary'63'_94 (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3722
                      (coe
                         d_stretch_98 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                            (coe v3))
                         (coe v4)))
                   (coe
                      d_checks_112 (coe v0)
                      (coe
                         MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                         (coe v3))
                      (coe v4)))
                (coe
                   d_checks_112 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                      (coe v3))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.pick-by
d_pick'45'by_126 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  Bool -> MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374
d_pick'45'by_126 v0 v1 v2
  = if coe v2
      then coe v1
      else coe
             MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_T'8320'_1126
             (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_room_410 (coe v1))
             (coe d_max'45'entry_12 (coe v0))
-- Once.CCC.Codegen.RoomChecks.re
d_re_136 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_re_136 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3622 v3 v4
               -> coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3622 (coe v3)
                       (coe v0))
             _ -> coe v1
      _ -> coe v1
-- Once.CCC.Codegen.RoomChecks.reserve
d_reserve_146 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_reserve_146 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_re_136 (coe v0) (coe v2))
             (coe d_reserve_146 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.pick-of
d_pick'45'of_156 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374
d_pick'45'of_156 v0 v1
  = coe
      d_pick'45'by_126 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_consistent'63'_594
         (coe v1)
         (coe
            d_reserve_146
            (coe
               MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_past'8320'_400 (coe v1))
            (coe
               d_checks_112 (coe v1)
               (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
               (coe v0))))
-- Once.CCC.Codegen.RoomChecks.room-by
d_room'45'by_168 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_room'45'by_168 = erased
-- Once.CCC.Codegen.RoomChecks.pick-of-room
d_pick'45'of'45'room_182 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pick'45'of'45'room_182 = erased
-- Once.CCC.Codegen.RoomChecks.room-at
d_room'45'at_188 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658 -> Bool
d_room'45'at_188 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.room?
d_room'63'_190 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> Bool
d_room'63'_190 v0
  = coe
      d_room'45'at_188
      (coe
         MAlonzo.Code.Once.CCC.Machine.Footprint.d_room'45'of_28 (coe v0))
-- Once.CCC.Codegen.RoomChecks.till-check
d_till'45'check_194 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658
d_till'45'check_194 v0 v1 v2
  = case coe v2 of
      [] -> coe d_r0_24
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_room'63'_190 (coe v3)) (coe d_r0_24)
             (coe
                d__'8853''691'__18
                (coe
                   d_spend_84 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                      (coe v3))
                   (coe v3))
                (coe
                   d_till'45'check_194 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                      (coe v3))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.strip
d_strip_208 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_strip_208 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_room'63'_190 (coe v1)) (coe d_strip_208 (coe v2))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                (coe d_strip_208 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.Rooms.pick
d_pick_218 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374
d_pick_218 v0 v1
  = coe
      d_pick'45'of_156 (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.StackDepthTable.d_table_858 (coe v0)
         (coe d_reserve_146 (coe (0 :: Integer)) (coe v1)))
-- Once.CCC.Codegen.RoomChecks.Rooms.pick-room
d_pick'45'room_224 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pick'45'room_224 = erased
-- Once.CCC.Codegen.RoomChecks.Rooms.rsv-of
d_rsv'45'of_228 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer
d_rsv'45'of_228 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_past'8320'_400
      (coe d_pick_218 (coe v0) (coe v1))
-- Once.CCC.Codegen.RoomChecks.Rooms.room-checks
d_room'45'checks_232 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_room'45'checks_232 v0 v1
  = coe
      d_reserve_146 (coe d_rsv'45'of_228 (coe v0) (coe v1))
      (coe
         d_checks_112 (coe d_pick_218 (coe v0) (coe v1))
         (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
         (coe v1))
-- Once.CCC.Codegen.RoomChecks.Rooms.room-checks-def
d_room'45'checks'45'def_238 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_room'45'checks'45'def_238 = erased
-- Once.CCC.Codegen.RoomChecks.Rooms.room-rest
d_room'45'rest_242 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_room'45'rest_242 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_drop_542 (coe (1 :: Integer))
      (coe
         d_room'45'checks_232 (coe v0)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v2)))
-- Once.CCC.Codegen.RoomChecks.Rooms.room-checks-∷
d_room'45'checks'45''8759'_256 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_room'45'checks'45''8759'_256 = erased
-- Once.CCC.Codegen.RoomChecks.Rooms.tbl
d_tbl_262 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374
d_tbl_262 v0 v1
  = coe d_pick_218 (coe v0) (coe d_strip_208 (coe v1))
-- Once.CCC.Codegen.RoomChecks.Rooms.tbl-rooms
d_tbl'45'rooms_268 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tbl'45'rooms_268 = erased
-- Once.CCC.Codegen.RoomChecks.Rooms.need
d_need_272 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3658
d_need_272 v0 v1 v2
  = coe
      d_till'45'check_194 (coe d_tbl_262 (coe v0) (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_before'45'from_262
         (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
         (coe v1) (coe v2))
      (coe MAlonzo.Code.Data.List.Base.du_drop_542 (coe v2) (coe v1))

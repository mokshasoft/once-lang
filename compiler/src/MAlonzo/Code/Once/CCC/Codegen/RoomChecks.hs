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

-- Once.CCC.Codegen.RoomChecks.entry-frame
d_entry'45'frame_8 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  Integer
d_entry'45'frame_8 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2922 v3 v4
                  -> coe v4
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.RoomChecks.max-entry
d_max'45'entry_12 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954
d__'8853''691'__18 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_2964
      (coe
         addInt
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_2960 (coe v0))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_2960 (coe v1)))
      (coe
         addInt
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_2962 (coe v0))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_2962 (coe v1)))
-- Once.CCC.Codegen.RoomChecks.r0
d_r0_24 :: MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954
d_r0_24
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_2964
      (coe (0 :: Integer)) (coe (0 :: Integer))
-- Once.CCC.Codegen.RoomChecks.tot
d_tot_26 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954 -> Integer
d_tot_26 v0
  = coe
      addInt
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_2962 (coe v0))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_2960 (coe v0))
-- Once.CCC.Codegen.RoomChecks.cells
d_cells_30 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  Integer
d_cells_30 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3010 v2
           -> coe v2
         _ -> coe v1)
-- Once.CCC.Codegen.RoomChecks.stack-k
d_stack'45'k_34 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_60 -> Integer
d_stack'45'k_34 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'call_62 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_chk_328 (coe v0)
                (coe v1) (coe v3))
             (coe
                addInt (coe (1 :: Integer))
                (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_dep_304 v0 v3))
             (coe (0 :: Integer))
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'clo_64
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_clo'45'chk_310 v0 v1)
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_clo'45'dep_312
                   (coe v0)))
             (coe (0 :: Integer))
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'sig_66 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_sig'45'chk_314 (coe v0))
             (coe v3) (coe (0 :: Integer))
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'entry_68 v3 v4
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'label_70 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_72 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_74 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'ret_76
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'start_78 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'none_80
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.spend
d_spend_80 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954
d_spend_80 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_2964
      (coe d_cells_30 (coe v2))
      (coe
         d_stack'45'k_34 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_110 (coe v2)))
-- Once.CCC.Codegen.RoomChecks.boundary-k
d_boundary'45'k_88 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_60 -> Bool
d_boundary'45'k_88 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'call_62 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'clo_64
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'sig_66 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'entry_68 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'label_70 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_72 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_74 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'ret_76
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'start_78 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'none_80
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.boundary?
d_boundary'63'_90 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 -> Bool
d_boundary'63'_90 v0
  = coe
      d_boundary'45'k_88
      (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_110 (coe v0))
-- Once.CCC.Codegen.RoomChecks.stretch
d_stretch_94 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_36 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954
d_stretch_94 v0 v1 v2
  = case coe v2 of
      [] -> coe d_r0_24
      (:) v3 v4
        -> coe
             d__'8853''691'__18
             (coe
                d_spend_80 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_140 (coe v1)
                   (coe v3))
                (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_boundary'63'_90 (coe v3)) (coe d_r0_24)
                (coe
                   d_stretch_94 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_140 (coe v1)
                      (coe v3))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.checks
d_checks_108 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_36 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_checks_108 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_boundary'63'_90 (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3018
                      (coe
                         d_stretch_94 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_140 (coe v1)
                            (coe v3))
                         (coe v4)))
                   (coe
                      d_checks_108 (coe v0)
                      (coe
                         MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_140 (coe v1)
                         (coe v3))
                      (coe v4)))
                (coe
                   d_checks_108 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_140 (coe v1)
                      (coe v3))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.pick-by
d_pick'45'by_122 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284 ->
  Bool -> MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284
d_pick'45'by_122 v0 v1 v2
  = if coe v2
      then coe v1
      else coe
             MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_T'8320'_1024
             (coe d_max'45'entry_12 (coe v0))
-- Once.CCC.Codegen.RoomChecks.re
d_re_132 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994
d_re_132 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2928 v3 v4
               -> coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2928 (coe v3)
                       (coe v0))
             _ -> coe v1
      _ -> coe v1
-- Once.CCC.Codegen.RoomChecks.reserve
d_reserve_142 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_reserve_142 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_re_132 (coe v0) (coe v2))
             (coe d_reserve_142 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.pick-of
d_pick'45'of_152 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284
d_pick'45'of_152 v0 v1
  = coe
      d_pick'45'by_122 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_consistent'63'_492
         (coe v1)
         (coe
            d_reserve_142
            (coe
               MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_past'8320'_308 (coe v1))
            (coe
               d_checks_108 (coe v1)
               (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_38)
               (coe v0))))
-- Once.CCC.Codegen.RoomChecks.pick
d_pick_158 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284
d_pick_158 v0
  = coe
      d_pick'45'of_152 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.StackDepthTable.d_table_846
         (coe d_reserve_142 (coe (0 :: Integer)) (coe v0)))
-- Once.CCC.Codegen.RoomChecks.rsv-of
d_rsv'45'of_162 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer
d_rsv'45'of_162 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_past'8320'_308
      (coe d_pick_158 (coe v0))
-- Once.CCC.Codegen.RoomChecks.room-checks
d_room'45'checks_166 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_room'45'checks_166 v0
  = coe
      d_reserve_142 (coe d_rsv'45'of_162 (coe v0))
      (coe
         d_checks_108 (coe d_pick_158 (coe v0))
         (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_38)
         (coe v0))
-- Once.CCC.Codegen.RoomChecks.room-checks-def
d_room'45'checks'45'def_172 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_room'45'checks'45'def_172 = erased
-- Once.CCC.Codegen.RoomChecks.room-rest
d_room'45'rest_176 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_room'45'rest_176 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_drop_542 (coe (1 :: Integer))
      (coe
         d_room'45'checks_166
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)))
-- Once.CCC.Codegen.RoomChecks.room-checks-∷
d_room'45'checks'45''8759'_190 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_room'45'checks'45''8759'_190 = erased
-- Once.CCC.Codegen.RoomChecks.room-at
d_room'45'at_196 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954 -> Bool
d_room'45'at_196 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.room?
d_room'63'_198 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 -> Bool
d_room'63'_198 v0
  = coe
      d_room'45'at_196
      (coe
         MAlonzo.Code.Once.CCC.Machine.Footprint.d_room'45'of_28 (coe v0))
-- Once.CCC.Codegen.RoomChecks.till-check
d_till'45'check_202 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_36 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954
d_till'45'check_202 v0 v1 v2
  = case coe v2 of
      [] -> coe d_r0_24
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_room'63'_198 (coe v3)) (coe d_r0_24)
             (coe
                d__'8853''691'__18
                (coe
                   d_spend_80 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_140 (coe v1)
                      (coe v3))
                   (coe v3))
                (coe
                   d_till'45'check_202 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_140 (coe v1)
                      (coe v3))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.strip
d_strip_216 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_strip_216 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_room'63'_198 (coe v1)) (coe d_strip_216 (coe v2))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                (coe d_strip_216 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.RoomChecks.tbl
d_tbl_222 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_284
d_tbl_222 v0 = coe d_pick_158 (coe d_strip_216 (coe v0))
-- Once.CCC.Codegen.RoomChecks.need
d_need_226 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2954
d_need_226 v0 v1
  = coe
      d_till'45'check_202 (coe d_tbl_222 (coe v0))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_before'45'from_172
         (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_38)
         (coe v0) (coe v1))
      (coe MAlonzo.Code.Data.List.Base.du_drop_542 (coe v1) (coe v0))

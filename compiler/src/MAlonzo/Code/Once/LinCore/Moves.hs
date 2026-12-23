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

module MAlonzo.Code.Once.LinCore.Moves where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.Moves._.FlatState
d_FlatState_12 a0 = ()
-- Once.LinCore.Moves._.flat-step-straight
d_flat'45'step'45'straight_180 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'step'45'straight_180 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'step'45'straight_1270
      (coe v0)
-- Once.LinCore.Moves._.straight-go
d_straight'45'go_402 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_straight'45'go_402 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_straight'45'go_1254 (coe v0)
-- Once.LinCore.Moves._.FlatState.falloc
d_falloc_442 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_falloc_442 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.LinCore.Moves._.FlatState.fclosure
d_fclosure_444 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_444 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.LinCore.Moves._.FlatState.flink
d_flink_446 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_446 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.LinCore.Moves._.FlatState.floc
d_floc_448 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_floc_448 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.LinCore.Moves._.FlatState.fpc
d_fpc_450 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_450 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.LinCore.Moves._.FlatState.fret
d_fret_452 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_452 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.LinCore.Moves._.writeLoc
d_writeLoc_512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_writeLoc_512 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1912 (coe v0)
-- Once.LinCore.Moves._.writeStackMem
d_writeStackMem_532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeStackMem_532 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeStackMem_1742 (coe v0)
-- Once.LinCore.Moves._.writeStackMem-aux
d_writeStackMem'45'aux_534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeStackMem'45'aux_534 ~v0 = du_writeStackMem'45'aux_534
du_writeStackMem'45'aux_534 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_writeStackMem'45'aux_534 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeStackMem'45'aux_1734
      v4 v5 v6 v7
-- Once.LinCore.Moves.Seg
d_Seg_536 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] -> ()
d_Seg_536 = erased
-- Once.LinCore.Moves.slot
d_slot_550 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_slot_550 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
      (MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1620
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)))
      v1
-- Once.LinCore.Moves.gate
d_gate_562 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gate_562 = erased
-- Once.LinCore.Moves.load-step
d_load'45'step_578 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'step_578 = erased
-- Once.LinCore.Moves.store-step
d_store'45'step_602 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'step_602 = erased
-- Once.LinCore.Moves.ws-same
d_ws'45'same_622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ws'45'same_622 = erased
-- Once.LinCore.Moves._.go
d_go_640 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_640 = erased
-- Once.LinCore.Moves.ws-other
d_ws'45'other_656 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ws'45'other_656 = erased
-- Once.LinCore.Moves._.go
d_go_678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_678 = erased
-- Once.LinCore.Moves.ws-frame
d_ws'45'frame_694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ws'45'frame_694 = erased
-- Once.LinCore.Moves._.go
d_go_716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_716 = erased
-- Once.LinCore.Moves.store-same
d_store'45'same_728 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'same_728 = erased
-- Once.LinCore.Moves.store-other
d_store'45'other_748 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'other_748 = erased
-- Once.LinCore.Moves.store-frame
d_store'45'frame_774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'frame_774 = erased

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

module MAlonzo.Code.Once.CCC.Machine.PushPop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.CCC.Machine.PushPop._.FlatState
d_FlatState_14 a0 = ()
-- Once.CCC.Machine.PushPop._.do-pop
d_do'45'pop_70 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'pop_70 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'pop_2458 (coe v0)
-- Once.CCC.Machine.PushPop._.do-push
d_do'45'push_72 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'push_72 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'push_2414 (coe v0)
-- Once.CCC.Machine.PushPop._.do-push-at
d_do'45'push'45'at_74 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'push'45'at_74 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'push'45'at_2420 (coe v0)
-- Once.CCC.Machine.PushPop._.flat-fault
d_flat'45'fault_172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'fault_172 ~v0 = du_flat'45'fault_172
du_flat'45'fault_172 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_flat'45'fault_172
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_flat'45'fault_162
-- Once.CCC.Machine.PushPop._.pop-at
d_pop'45'at_284 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_pop'45'at_284 ~v0 = du_pop'45'at_284
du_pop'45'at_284 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_pop'45'at_284
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'at_2442
-- Once.CCC.Machine.PushPop._.pop-mem
d_pop'45'mem_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_pop'45'mem_286 ~v0 = du_pop'45'mem_286
du_pop'45'mem_286 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_pop'45'mem_286
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'mem_2430
-- Once.CCC.Machine.PushPop._.pop-ok
d_pop'45'ok_288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 -> Bool
d_pop'45'ok_288 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_pop'45'ok_2452 (coe v0)
-- Once.CCC.Machine.PushPop._.push-if
d_push'45'if_292 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_push'45'if_292 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_push'45'if_2398 (coe v0)
-- Once.CCC.Machine.PushPop._.push-word
d_push'45'word_296 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_push'45'word_296 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_push'45'word_2392 (coe v0)
-- Once.CCC.Machine.PushPop._.FlatState.falloc
d_falloc_444 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_falloc_444 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Machine.PushPop._.FlatState.fclosure
d_fclosure_446 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_446 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Machine.PushPop._.FlatState.flink
d_flink_448 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_448 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Machine.PushPop._.FlatState.floc
d_floc_450 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_floc_450 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Machine.PushPop._.FlatState.fpc
d_fpc_452 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_452 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Machine.PushPop._.FlatState.fret
d_fret_454 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_454 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Machine.PushPop.push-if-keeps
d_push'45'if'45'keeps_492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> ()) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny -> AgdaAny
d_push'45'if'45'keeps_492 ~v0 ~v1 v2 v3 ~v4 v5 v6 v7
  = du_push'45'if'45'keeps_492 v2 v3 v5 v6 v7
du_push'45'if'45'keeps_492 ::
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny -> AgdaAny
du_push'45'if'45'keeps_492 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> if coe v5
             then coe v3
             else (case coe v1 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6 -> coe v2 v6 erased
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
                     _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.PushPop.push-keeps
d_push'45'keeps_548 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
d_push'45'keeps_548 v0 ~v1 v2 v3 = du_push'45'keeps_548 v0 v2 v3
du_push'45'keeps_548 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
du_push'45'keeps_548 v0 v1 v2
  = coe
      du_go_564
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1242 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v2))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 (coe v1)))
-- Once.CCC.Machine.PushPop._.go
d_go_564 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
d_go_564 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_go_564 v4 v5 v6
du_go_564 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
du_go_564 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v1 v3 erased
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.PushPop.push-at-keeps
d_push'45'at'45'keeps_586 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny -> AgdaAny
d_push'45'at'45'keeps_586 v0 ~v1 v2 v3 v4
  = du_push'45'at'45'keeps_586 v0 v2 v3 v4
du_push'45'at'45'keeps_586 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny -> AgdaAny
du_push'45'at'45'keeps_586 v0 v1 v2 v3
  = coe
      du_push'45'if'45'keeps_492
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1242 (coe v0)
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v3))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 (coe v1)
               (coe v2))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1242 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v3))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 (coe v1)
            (coe v2)))
-- Once.CCC.Machine.PushPop.popped
d_popped_596 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_popped_596 ~v0 v1 v2 = du_popped_596 v1 v2
du_popped_596 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_popped_596 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'mem_2430 v0
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1068
            (MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1))
            (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1564
               (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v1)))
            (0 :: Integer))
         (MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1382
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v1)))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v1)))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v1))
-- Once.CCC.Machine.PushPop.pop-at-keeps
d_pop'45'at'45'keeps_610 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> ()) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
d_pop'45'at'45'keeps_610 ~v0 ~v1 v2 ~v3 ~v4 v5 v6
  = du_pop'45'at'45'keeps_610 v2 v5 v6
du_pop'45'at'45'keeps_610 ::
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
du_pop'45'at'45'keeps_610 v0 v1 v2
  = if coe v0 then coe v1 erased else coe v2
-- Once.CCC.Machine.PushPop.pop-keeps
d_pop'45'keeps_638 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
d_pop'45'keeps_638 v0 ~v1 v2 v3 = du_pop'45'keeps_638 v0 v2 v3
du_pop'45'keeps_638 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
du_pop'45'keeps_638 v0 v1 v2
  = coe
      du_pop'45'at'45'keeps_610
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_pop'45'ok_2452 (coe v0)
         (coe v1)
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v2)))
-- Once.CCC.Machine.PushPop.pop-mem-keeps
d_pop'45'mem'45'keeps_662 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pop'45'mem'45'keeps_662 = erased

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

module MAlonzo.Code.Once.CCC.Machine.FlatLeft where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.CCC.Machine.FlatLeft.LeftFree
d_LeftFree_8 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> ()
d_LeftFree_8 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres._.writeLoc
d_writeLoc_40 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_writeLoc_40 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1854 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_72 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'addr'45'at'45'resolved_72 ~v0
  = du_exec'45'addr'45'at'45'resolved_72
du_exec'45'addr'45'at'45'resolved_72 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'addr'45'at'45'resolved_72
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'at'45'resolved_2676
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_74 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'addr'45'in'45'block_74 ~v0
  = du_exec'45'addr'45'in'45'block_74
du_exec'45'addr'45'in'45'block_74 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'addr'45'in'45'block_74
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'in'45'block_2664
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_76 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'at'45'resolved_76 ~v0
  = du_exec'45'load'45'at'45'resolved_76
du_exec'45'load'45'at'45'resolved_76 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'at'45'resolved_76
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'at'45'resolved_2612
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_82 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'via'45'resolved_82 ~v0
  = du_exec'45'load'45'via'45'resolved_82
du_exec'45'load'45'via'45'resolved_82 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'via'45'resolved_82
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'via'45'resolved_2528
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-load-with-value
d_exec'45'load'45'with'45'value_84 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'with'45'value_84 ~v0
  = du_exec'45'load'45'with'45'value_84
du_exec'45'load'45'with'45'value_84 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'with'45'value_84
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'with'45'value_2516
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_86 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'at'45'resolved_86 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'at'45'resolved_2646
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-store-in-block
d_exec'45'store'45'in'45'block_88 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'in'45'block_88 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'in'45'block_2636
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_90 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'via'45'resolved_90 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'via'45'resolved_2590
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.rec-load
d_rec'45'load_116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_rec'45'load_116 ~v0 = du_rec'45'load_116
du_rec'45'load_116 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_rec'45'load_116
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'load_2558
-- Once.CCC.Machine.FlatLeft.LeftPres._.rec-load-value
d_rec'45'load'45'value_118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_rec'45'load'45'value_118 ~v0 = du_rec'45'load'45'value_118
du_rec'45'load'45'value_118 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_rec'45'load'45'value_118
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'load'45'value_2540
-- Once.CCC.Machine.FlatLeft.LeftPres._.rec-store
d_rec'45'store_120 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_rec'45'store_120 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rec'45'store_2600 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-abstract
d_exec'45'abstract_196 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_196 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6938
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-trace
d_exec'45'trace_222 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'trace_222 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'trace_6940 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.load-src
d_load'45'src_270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_load'45'src_270 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'src_6794 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.store-place
d_store'45'place_358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_store'45'place_358 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'place_6874 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState
d_FlatState_396 a0 = ()
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-branch-at
d_do'45'branch'45'at_432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'branch'45'at_432 ~v0 = du_do'45'branch'45'at_432
du_do'45'branch'45'at_432 ::
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'branch'45'at_432
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'branch'45'at_990
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-branch-test
d_do'45'branch'45'test_434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'branch'45'test_434 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'branch'45'test_1014
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-call-at
d_do'45'call'45'at_438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'at_438 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'at_1874 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-call-code
d_do'45'call'45'code_440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'code_440 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'code_1882
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-call-sv
d_do'45'call'45'sv_444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'sv_444 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'sv_1906 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-jump
d_do'45'jump_448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'jump_448 ~v0 = du_do'45'jump_448
du_do'45'jump_448 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'jump_448
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'jump_982
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-nz
d_do'45'nz_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'nz_450 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'nz_1338 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-ret
d_do'45'ret_458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'ret_458 ~v0 = du_do'45'ret_458
du_do'45'ret_458 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'ret_458
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'ret_1560
-- Once.CCC.Machine.FlatLeft.LeftPres._.flat-exec-instr
d_flat'45'exec'45'instr_546 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'exec'45'instr_546 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'exec'45'instr_2502
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.falloc
d_falloc_826 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_falloc_826 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.fclosure
d_fclosure_828 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_828 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.flink
d_flink_830 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_830 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.floc
d_floc_832 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_floc_832 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.fpc
d_fpc_834 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_834 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.fret
d_fret_836 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_836 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres.lft
d_lft_864 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_lft_864 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1076 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres.writeLoc-left
d_writeLoc'45'left_872 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'left_872 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.load-with-left
d_load'45'with'45'left_908 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'with'45'left_908 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.load-via-left
d_load'45'via'45'left_926 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'via'45'left_926 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.store-via-left
d_store'45'via'45'left_944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'via'45'left_944 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.rec-load-left
d_rec'45'load'45'left_964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'load'45'left_964 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres._.go
d_go_982 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_982 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.rec-store-left
d_rec'45'store'45'left_1004 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'store'45'left_1004 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.load-at-left
d_load'45'at'45'left_1042 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'at'45'left_1042 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.store-in-block-left
d_store'45'in'45'block'45'left_1066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'in'45'block'45'left_1066 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.store-at-left
d_store'45'at'45'left_1090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'at'45'left_1090 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.addr-in-block-left
d_addr'45'in'45'block'45'left_1118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addr'45'in'45'block'45'left_1118 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.addr-at-left
d_addr'45'at'45'left_1142 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addr'45'at'45'left_1142 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.src-left
d_src'45'left_1170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_src'45'left_1170 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.place-left
d_place'45'left_1246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_place'45'left_1246 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.abs-left
d_abs'45'left_1280 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_abs'45'left_1280 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.trace-left
d_trace'45'left_1288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_trace'45'left_1288 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.exec-abstract-left
d_exec'45'abstract'45'left_1428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'abstract'45'left_1428 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.flft
d_flft_1432 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Bool
d_flft_1432 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1076
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
-- Once.CCC.Machine.FlatLeft.LeftPres.do-jump-left
d_do'45'jump'45'left_1440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'jump'45'left_1440 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-branch-at-left
d_do'45'branch'45'at'45'left_1454 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'branch'45'at'45'left_1454 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-test-left
d_do'45'test'45'left_1472 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'test'45'left_1472 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-nz-left
d_do'45'nz'45'left_1492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'nz'45'left_1492 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-ret-left
d_do'45'ret'45'left_1512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'left_1512 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-call-at-left
d_do'45'call'45'at'45'left_1534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'at'45'left_1534 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-call-code-left
d_do'45'call'45'code'45'left_1548 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'code'45'left_1548 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-call-sv-left
d_do'45'call'45'sv'45'left_1578 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'sv'45'left_1578 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.flat-exec-instr-left
d_flat'45'exec'45'instr'45'left_1608 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  AgdaAny ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'left_1608 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres._.writeLoc
d_writeLoc_1900 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_writeLoc_1900 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1854 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_1932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'addr'45'at'45'resolved_1932 ~v0
  = du_exec'45'addr'45'at'45'resolved_1932
du_exec'45'addr'45'at'45'resolved_1932 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'addr'45'at'45'resolved_1932
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'at'45'resolved_2676
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_1934 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'addr'45'in'45'block_1934 ~v0
  = du_exec'45'addr'45'in'45'block_1934
du_exec'45'addr'45'in'45'block_1934 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'addr'45'in'45'block_1934
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'in'45'block_2664
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_1936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'at'45'resolved_1936 ~v0
  = du_exec'45'load'45'at'45'resolved_1936
du_exec'45'load'45'at'45'resolved_1936 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'at'45'resolved_1936
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'at'45'resolved_2612
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_1942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'via'45'resolved_1942 ~v0
  = du_exec'45'load'45'via'45'resolved_1942
du_exec'45'load'45'via'45'resolved_1942 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'via'45'resolved_1942
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'via'45'resolved_2528
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-load-with-value
d_exec'45'load'45'with'45'value_1944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'with'45'value_1944 ~v0
  = du_exec'45'load'45'with'45'value_1944
du_exec'45'load'45'with'45'value_1944 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'with'45'value_1944
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'with'45'value_2516
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_1946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'at'45'resolved_1946 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'at'45'resolved_2646
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-store-in-block
d_exec'45'store'45'in'45'block_1948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'in'45'block_1948 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'in'45'block_2636
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_1950 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'via'45'resolved_1950 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'via'45'resolved_2590
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.rec-load
d_rec'45'load_1976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_rec'45'load_1976 ~v0 = du_rec'45'load_1976
du_rec'45'load_1976 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_rec'45'load_1976
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'load_2558
-- Once.CCC.Machine.FlatLeft.FaultPres._.rec-load-value
d_rec'45'load'45'value_1978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_rec'45'load'45'value_1978 ~v0 = du_rec'45'load'45'value_1978
du_rec'45'load'45'value_1978 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_rec'45'load'45'value_1978
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'load'45'value_2540
-- Once.CCC.Machine.FlatLeft.FaultPres._.rec-store
d_rec'45'store_1980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_rec'45'store_1980 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rec'45'store_2600 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-abstract
d_exec'45'abstract_2056 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_2056 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6938
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-sigop-faults
d_exec'45'sigop'45'faults_2070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_exec'45'sigop'45'faults_2070 ~v0
  = du_exec'45'sigop'45'faults_2070
du_exec'45'sigop'45'faults_2070 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_exec'45'sigop'45'faults_2070 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'sigop'45'faults_4974
      v0 v2 v3
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-sigop-faults-of
d_exec'45'sigop'45'faults'45'of_2072 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_exec'45'sigop'45'faults'45'of_2072 ~v0
  = du_exec'45'sigop'45'faults'45'of_2072
du_exec'45'sigop'45'faults'45'of_2072 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_exec'45'sigop'45'faults'45'of_2072 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'sigop'45'faults'45'of_4952
      v0 v2 v3 v4
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-sigop-halts
d_exec'45'sigop'45'halts_2074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_exec'45'sigop'45'halts_2074 ~v0 = du_exec'45'sigop'45'halts_2074
du_exec'45'sigop'45'halts_2074 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_exec'45'sigop'45'halts_2074 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'sigop'45'halts_5004
      v0 v2 v3
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-sigop-halts-of
d_exec'45'sigop'45'halts'45'of_2076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_exec'45'sigop'45'halts'45'of_2076 ~v0
  = du_exec'45'sigop'45'halts'45'of_2076
du_exec'45'sigop'45'halts'45'of_2076 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_exec'45'sigop'45'halts'45'of_2076 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'sigop'45'halts'45'of_4984
      v0 v2 v3 v4
-- Once.CCC.Machine.FlatLeft.FaultPres._.load-src
d_load'45'src_2130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_load'45'src_2130 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'src_6794 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.reg-guard
d_reg'45'guard_2164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_reg'45'guard_2164 ~v0 = du_reg'45'guard_2164
du_reg'45'guard_2164 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_reg'45'guard_2164
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'guard_6784
-- Once.CCC.Machine.FlatLeft.FaultPres._.store-place
d_store'45'place_2218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_store'45'place_2218 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'place_6874 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState
d_FlatState_2256 a0 = ()
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-branch-at
d_do'45'branch'45'at_2292 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'branch'45'at_2292 ~v0 = du_do'45'branch'45'at_2292
du_do'45'branch'45'at_2292 ::
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'branch'45'at_2292
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'branch'45'at_990
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-branch-test
d_do'45'branch'45'test_2294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'branch'45'test_2294 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'branch'45'test_1014
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-call-at
d_do'45'call'45'at_2298 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'at_2298 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'at_1874 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-call-code
d_do'45'call'45'code_2300 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'code_2300 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'code_1882
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-call-sv
d_do'45'call'45'sv_2304 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'sv_2304 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'sv_1906 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-jump
d_do'45'jump_2308 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'jump_2308 ~v0 = du_do'45'jump_2308
du_do'45'jump_2308 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'jump_2308
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'jump_982
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-nz
d_do'45'nz_2310 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'nz_2310 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'nz_1338 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-ret
d_do'45'ret_2318 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'ret_2318 ~v0 = du_do'45'ret_2318
du_do'45'ret_2318 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'ret_2318
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'ret_1560
-- Once.CCC.Machine.FlatLeft.FaultPres._.flat-exec-instr
d_flat'45'exec'45'instr_2406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'exec'45'instr_2406 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'exec'45'instr_2502
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.pop-mem
d_pop'45'mem_2528 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_pop'45'mem_2528 ~v0 = du_pop'45'mem_2528
du_pop'45'mem_2528 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_pop'45'mem_2528
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'mem_2430
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.falloc
d_falloc_2686 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_falloc_2686 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.fclosure
d_fclosure_2688 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_2688 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.flink
d_flink_2690 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_2690 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.floc
d_floc_2692 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_floc_2692 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.fpc
d_fpc_2694 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_2694 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.fret
d_fret_2696 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_2696 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres.flt
d_flt_2724 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_flt_2724 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1078 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres.hlt
d_hlt_2726 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_hlt_2726 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres.writeLoc-fault
d_writeLoc'45'fault_2734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'fault_2734 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.load-with-fault
d_load'45'with'45'fault_2770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'with'45'fault_2770 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.load-via-fault
d_load'45'via'45'fault_2788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'via'45'fault_2788 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.rec-load-fault
d_rec'45'load'45'fault_2810 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'load'45'fault_2810 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres._.go
d_go_2830 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_2830 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.store-via-fault
d_store'45'via'45'fault_2848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'via'45'fault_2848 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.rec-store-fault
d_rec'45'store'45'fault_2870 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'store'45'fault_2870 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.load-at-fault
d_load'45'at'45'fault_2910 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'at'45'fault_2910 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.store-in-block-fault
d_store'45'in'45'block'45'fault_2936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'in'45'block'45'fault_2936 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.store-at-fault
d_store'45'at'45'fault_2960 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'at'45'fault_2960 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.addr-in-block-fault
d_addr'45'in'45'block'45'fault_2990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addr'45'in'45'block'45'fault_2990 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.addr-at-fault
d_addr'45'at'45'fault_3014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addr'45'at'45'fault_3014 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.src-fault
d_src'45'fault_3044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_src'45'fault_3044 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.place-fault
d_place'45'fault_3128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_place'45'fault_3128 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.or-fault
d_or'45'fault_3166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_or'45'fault_3166 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.sigop-fault
d_sigop'45'fault_3186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'fault_3186 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres._.go
d_go_3204 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_3204 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.guard-flt
d_guard'45'flt_3218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'flt_3218 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.link-flt
d_link'45'flt_3238 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_link'45'flt_3238 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres._.⊥-t
d_'8869''45't_3250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  () -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_'8869''45't_3250 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6
  = du_'8869''45't_3250
du_'8869''45't_3250 :: AgdaAny
du_'8869''45't_3250 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.FlatLeft.FaultPres.abs-fault
d_abs'45'fault_3262 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_abs'45'fault_3262 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.fflt
d_fflt_3404 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Bool
d_fflt_3404 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1078
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
-- Once.CCC.Machine.FlatLeft.FaultPres.fhlt
d_fhlt_3408 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Bool
d_fhlt_3408 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
-- Once.CCC.Machine.FlatLeft.FaultPres.do-jump-fault
d_do'45'jump'45'fault_3416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'jump'45'fault_3416 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-branch-at-fault
d_do'45'branch'45'at'45'fault_3430 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'branch'45'at'45'fault_3430 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-test-fault
d_do'45'test'45'fault_3448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'test'45'fault_3448 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-nz-fault
d_do'45'nz'45'fault_3468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'nz'45'fault_3468 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-ret-fault
d_do'45'ret'45'fault_3492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'fault_3492 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-call-at-fault
d_do'45'call'45'at'45'fault_3516 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'at'45'fault_3516 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-call-code-fault
d_do'45'call'45'code'45'fault_3530 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'code'45'fault_3530 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-call-sv-fault
d_do'45'call'45'sv'45'fault_3562 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'sv'45'fault_3562 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.pop-fault
d_pop'45'fault_3594 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pop'45'fault_3594 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.flat-exec-instr-fault
d_flat'45'exec'45'instr'45'fault_3612 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'fault_3612 = erased

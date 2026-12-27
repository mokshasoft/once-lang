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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> ()
d_LeftFree_8 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres._.writeLoc
d_writeLoc_40 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_writeLoc_40 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1912 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_72 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'addr'45'at'45'resolved_72 ~v0
  = du_exec'45'addr'45'at'45'resolved_72
du_exec'45'addr'45'at'45'resolved_72 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'addr'45'at'45'resolved_72
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'at'45'resolved_2734
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_74 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'addr'45'in'45'block_74 ~v0
  = du_exec'45'addr'45'in'45'block_74
du_exec'45'addr'45'in'45'block_74 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'addr'45'in'45'block_74
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'in'45'block_2722
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_76 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'load'45'at'45'resolved_76 ~v0
  = du_exec'45'load'45'at'45'resolved_76
du_exec'45'load'45'at'45'resolved_76 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'load'45'at'45'resolved_76
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'at'45'resolved_2670
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_82 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'load'45'via'45'resolved_82 ~v0
  = du_exec'45'load'45'via'45'resolved_82
du_exec'45'load'45'via'45'resolved_82 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'load'45'via'45'resolved_82
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'via'45'resolved_2586
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-load-with-value
d_exec'45'load'45'with'45'value_84 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'load'45'with'45'value_84 ~v0
  = du_exec'45'load'45'with'45'value_84
du_exec'45'load'45'with'45'value_84 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'load'45'with'45'value_84
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'with'45'value_2574
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_86 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'store'45'at'45'resolved_86 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'at'45'resolved_2704
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-store-in-block
d_exec'45'store'45'in'45'block_88 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'store'45'in'45'block_88 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'in'45'block_2694
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_90 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'store'45'via'45'resolved_90 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'via'45'resolved_2648
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.rec-load
d_rec'45'load_116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_rec'45'load_116 ~v0 = du_rec'45'load_116
du_rec'45'load_116 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_rec'45'load_116
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'load_2616
-- Once.CCC.Machine.FlatLeft.LeftPres._.rec-load-value
d_rec'45'load'45'value_118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_rec'45'load'45'value_118 ~v0 = du_rec'45'load'45'value_118
du_rec'45'load'45'value_118 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_rec'45'load'45'value_118
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'load'45'value_2598
-- Once.CCC.Machine.FlatLeft.LeftPres._.rec-store
d_rec'45'store_120 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_rec'45'store_120 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rec'45'store_2658 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-abstract
d_exec'45'abstract_198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_198 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7076
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.exec-trace
d_exec'45'trace_224 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'trace_224 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'trace_7078 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.load-src
d_load'45'src_272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3738 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_load'45'src_272 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'src_6932 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.store-place
d_store'45'place_362 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3730 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_store'45'place_362 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'place_7012 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState
d_FlatState_400 a0 = ()
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-branch-at
d_do'45'branch'45'at_436 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'branch'45'at_436 ~v0 = du_do'45'branch'45'at_436
du_do'45'branch'45'at_436 ::
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'branch'45'at_436
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'branch'45'at_990
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-branch-test
d_do'45'branch'45'test_438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'branch'45'test_438 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'branch'45'test_1014
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-call-at
d_do'45'call'45'at_442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'at_442 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'at_1874 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-call-code
d_do'45'call'45'code_444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'code_444 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'code_1882
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-call-sv
d_do'45'call'45'sv_448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'sv_448 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'sv_1906 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-jump
d_do'45'jump_452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'jump_452 ~v0 = du_do'45'jump_452
du_do'45'jump_452 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'jump_452
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'jump_982
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-nz
d_do'45'nz_454 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'nz_454 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'nz_1338 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.do-ret
d_do'45'ret_462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'ret_462 ~v0 = du_do'45'ret_462
du_do'45'ret_462 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'ret_462
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'ret_1560
-- Once.CCC.Machine.FlatLeft.LeftPres._.flat-exec-instr
d_flat'45'exec'45'instr_550 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'exec'45'instr_550 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'exec'45'instr_2500
      (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.falloc
d_falloc_830 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_falloc_830 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.fclosure
d_fclosure_832 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_832 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.flink
d_flink_834 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_834 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.floc
d_floc_836 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_floc_836 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.fpc
d_fpc_838 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_838 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres._.FlatState.fret
d_fret_840 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_840 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres.lft
d_lft_868 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
d_lft_868 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v0)
-- Once.CCC.Machine.FlatLeft.LeftPres.writeLoc-left
d_writeLoc'45'left_876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'left_876 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.load-with-left
d_load'45'with'45'left_912 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'with'45'left_912 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.load-via-left
d_load'45'via'45'left_930 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'via'45'left_930 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.store-via-left
d_store'45'via'45'left_948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'via'45'left_948 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.rec-load-left
d_rec'45'load'45'left_968 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'load'45'left_968 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres._.go
d_go_986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_986 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.rec-store-left
d_rec'45'store'45'left_1008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'store'45'left_1008 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.load-at-left
d_load'45'at'45'left_1046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'at'45'left_1046 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.store-in-block-left
d_store'45'in'45'block'45'left_1070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'in'45'block'45'left_1070 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.store-at-left
d_store'45'at'45'left_1094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'at'45'left_1094 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.addr-in-block-left
d_addr'45'in'45'block'45'left_1122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addr'45'in'45'block'45'left_1122 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.addr-at-left
d_addr'45'at'45'left_1146 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addr'45'at'45'left_1146 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.src-left
d_src'45'left_1174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3738 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_src'45'left_1174 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.place-left
d_place'45'left_1250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3730 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_place'45'left_1250 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.abs-left
d_abs'45'left_1284 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_abs'45'left_1284 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.trace-left
d_trace'45'left_1292 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_trace'45'left_1292 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.exec-abstract-left
d_exec'45'abstract'45'left_1432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'abstract'45'left_1432 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.flft
d_flft_1436 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Bool
d_flft_1436 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
-- Once.CCC.Machine.FlatLeft.LeftPres.do-jump-left
d_do'45'jump'45'left_1444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'jump'45'left_1444 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-branch-at-left
d_do'45'branch'45'at'45'left_1458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'branch'45'at'45'left_1458 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-test-left
d_do'45'test'45'left_1476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'test'45'left_1476 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-nz-left
d_do'45'nz'45'left_1496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'nz'45'left_1496 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-ret-left
d_do'45'ret'45'left_1516 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'left_1516 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-call-at-left
d_do'45'call'45'at'45'left_1538 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'at'45'left_1538 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-call-code-left
d_do'45'call'45'code'45'left_1552 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'code'45'left_1552 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.do-call-sv-left
d_do'45'call'45'sv'45'left_1582 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'sv'45'left_1582 = erased
-- Once.CCC.Machine.FlatLeft.LeftPres.flat-exec-instr-left
d_flat'45'exec'45'instr'45'left_1612 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  AgdaAny ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'left_1612 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres._.writeLoc
d_writeLoc_1904 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_writeLoc_1904 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1912 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_1936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'addr'45'at'45'resolved_1936 ~v0
  = du_exec'45'addr'45'at'45'resolved_1936
du_exec'45'addr'45'at'45'resolved_1936 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'addr'45'at'45'resolved_1936
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'at'45'resolved_2734
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_1938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'addr'45'in'45'block_1938 ~v0
  = du_exec'45'addr'45'in'45'block_1938
du_exec'45'addr'45'in'45'block_1938 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'addr'45'in'45'block_1938
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'in'45'block_2722
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_1940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'load'45'at'45'resolved_1940 ~v0
  = du_exec'45'load'45'at'45'resolved_1940
du_exec'45'load'45'at'45'resolved_1940 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'load'45'at'45'resolved_1940
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'at'45'resolved_2670
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_1946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'load'45'via'45'resolved_1946 ~v0
  = du_exec'45'load'45'via'45'resolved_1946
du_exec'45'load'45'via'45'resolved_1946 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'load'45'via'45'resolved_1946
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'via'45'resolved_2586
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-load-with-value
d_exec'45'load'45'with'45'value_1948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'load'45'with'45'value_1948 ~v0
  = du_exec'45'load'45'with'45'value_1948
du_exec'45'load'45'with'45'value_1948 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_exec'45'load'45'with'45'value_1948
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'with'45'value_2574
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_1950 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'store'45'at'45'resolved_1950 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'at'45'resolved_2704
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-store-in-block
d_exec'45'store'45'in'45'block_1952 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'store'45'in'45'block_1952 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'in'45'block_2694
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_1954 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_exec'45'store'45'via'45'resolved_1954 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'via'45'resolved_2648
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.rec-load
d_rec'45'load_1980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_rec'45'load_1980 ~v0 = du_rec'45'load_1980
du_rec'45'load_1980 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_rec'45'load_1980
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'load_2616
-- Once.CCC.Machine.FlatLeft.FaultPres._.rec-load-value
d_rec'45'load'45'value_1982 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_rec'45'load'45'value_1982 ~v0 = du_rec'45'load'45'value_1982
du_rec'45'load'45'value_1982 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_rec'45'load'45'value_1982
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'load'45'value_2598
-- Once.CCC.Machine.FlatLeft.FaultPres._.rec-store
d_rec'45'store_1984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_rec'45'store_1984 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rec'45'store_2658 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-abstract
d_exec'45'abstract_2062 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_2062 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7076
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-sigop-faults
d_exec'45'sigop'45'faults_2076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
d_exec'45'sigop'45'faults_2076 ~v0
  = du_exec'45'sigop'45'faults_2076
du_exec'45'sigop'45'faults_2076 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
du_exec'45'sigop'45'faults_2076 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'sigop'45'faults_5040
      v0 v2 v3
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-sigop-faults-of
d_exec'45'sigop'45'faults'45'of_2078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
d_exec'45'sigop'45'faults'45'of_2078 ~v0
  = du_exec'45'sigop'45'faults'45'of_2078
du_exec'45'sigop'45'faults'45'of_2078 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
du_exec'45'sigop'45'faults'45'of_2078 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'sigop'45'faults'45'of_5018
      v0 v2 v3 v4
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-sigop-halts
d_exec'45'sigop'45'halts_2080 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
d_exec'45'sigop'45'halts_2080 ~v0 = du_exec'45'sigop'45'halts_2080
du_exec'45'sigop'45'halts_2080 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
du_exec'45'sigop'45'halts_2080 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'sigop'45'halts_5070
      v0 v2 v3
-- Once.CCC.Machine.FlatLeft.FaultPres._.exec-sigop-halts-of
d_exec'45'sigop'45'halts'45'of_2082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
d_exec'45'sigop'45'halts'45'of_2082 ~v0
  = du_exec'45'sigop'45'halts'45'of_2082
du_exec'45'sigop'45'halts'45'of_2082 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
du_exec'45'sigop'45'halts'45'of_2082 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'sigop'45'halts'45'of_5050
      v0 v2 v3 v4
-- Once.CCC.Machine.FlatLeft.FaultPres._.load-src
d_load'45'src_2136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3738 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_load'45'src_2136 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'src_6932 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.reg-guard
d_reg'45'guard_2170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_reg'45'guard_2170 ~v0 = du_reg'45'guard_2170
du_reg'45'guard_2170 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_reg'45'guard_2170
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'guard_6922
-- Once.CCC.Machine.FlatLeft.FaultPres._.store-place
d_store'45'place_2226 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3730 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_store'45'place_2226 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'place_7012 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState
d_FlatState_2264 a0 = ()
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-branch-at
d_do'45'branch'45'at_2300 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'branch'45'at_2300 ~v0 = du_do'45'branch'45'at_2300
du_do'45'branch'45'at_2300 ::
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'branch'45'at_2300
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'branch'45'at_990
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-branch-test
d_do'45'branch'45'test_2302 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'branch'45'test_2302 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'branch'45'test_1014
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-call-at
d_do'45'call'45'at_2306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'at_2306 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'at_1874 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-call-code
d_do'45'call'45'code_2308 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'code_2308 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'code_1882
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-call-sv
d_do'45'call'45'sv_2312 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'call'45'sv_2312 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'call'45'sv_1906 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-jump
d_do'45'jump_2316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'jump_2316 ~v0 = du_do'45'jump_2316
du_do'45'jump_2316 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'jump_2316
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'jump_982
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-nz
d_do'45'nz_2318 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'nz_2318 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_do'45'nz_1338 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.do-ret
d_do'45'ret_2326 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_do'45'ret_2326 ~v0 = du_do'45'ret_2326
du_do'45'ret_2326 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_do'45'ret_2326
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_do'45'ret_1560
-- Once.CCC.Machine.FlatLeft.FaultPres._.flat-exec-instr
d_flat'45'exec'45'instr_2414 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'exec'45'instr_2414 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'exec'45'instr_2500
      (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.pop-mem
d_pop'45'mem_2536 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_pop'45'mem_2536 ~v0 = du_pop'45'mem_2536
du_pop'45'mem_2536 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_pop'45'mem_2536
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'mem_2428
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.falloc
d_falloc_2694 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_falloc_2694 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.fclosure
d_fclosure_2696 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_2696 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.flink
d_flink_2698 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_2698 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.floc
d_floc_2700 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_floc_2700 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.fpc
d_fpc_2702 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_2702 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres._.FlatState.fret
d_fret_2704 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_2704 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres.flt
d_flt_2732 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
d_flt_2732 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres.hlt
d_hlt_2734 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 -> Bool
d_hlt_2734 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124 (coe v0)
-- Once.CCC.Machine.FlatLeft.FaultPres.writeLoc-fault
d_writeLoc'45'fault_2742 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'fault_2742 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.load-with-fault
d_load'45'with'45'fault_2778 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'with'45'fault_2778 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.load-via-fault
d_load'45'via'45'fault_2796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'via'45'fault_2796 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.rec-load-fault
d_rec'45'load'45'fault_2818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'load'45'fault_2818 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres._.go
d_go_2838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_2838 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.store-via-fault
d_store'45'via'45'fault_2856 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'via'45'fault_2856 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.rec-store-fault
d_rec'45'store'45'fault_2878 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rec'45'store'45'fault_2878 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.load-at-fault
d_load'45'at'45'fault_2918 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'at'45'fault_2918 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.store-in-block-fault
d_store'45'in'45'block'45'fault_2944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'in'45'block'45'fault_2944 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.store-at-fault
d_store'45'at'45'fault_2968 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'at'45'fault_2968 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.addr-in-block-fault
d_addr'45'in'45'block'45'fault_2998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addr'45'in'45'block'45'fault_2998 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.addr-at-fault
d_addr'45'at'45'fault_3022 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addr'45'at'45'fault_3022 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.src-fault
d_src'45'fault_3052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3738 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_src'45'fault_3052 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.place-fault
d_place'45'fault_3136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3730 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_place'45'fault_3136 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.or-fault
d_or'45'fault_3174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_or'45'fault_3174 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.sigop-fault
d_sigop'45'fault_3194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'fault_3194 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres._.go
d_go_3212 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_3212 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.guard-flt
d_guard'45'flt_3226 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'flt_3226 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.link-flt
d_link'45'flt_3246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_link'45'flt_3246 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres._.⊥-t
d_'8869''45't_3258 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  () -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_'8869''45't_3258 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6
  = du_'8869''45't_3258
du_'8869''45't_3258 :: AgdaAny
du_'8869''45't_3258 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.FlatLeft.FaultPres.abs-fault
d_abs'45'fault_3270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_abs'45'fault_3270 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.fflt
d_fflt_3412 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Bool
d_fflt_3412 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
-- Once.CCC.Machine.FlatLeft.FaultPres.fhlt
d_fhlt_3416 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Bool
d_fhlt_3416 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
-- Once.CCC.Machine.FlatLeft.FaultPres.do-jump-fault
d_do'45'jump'45'fault_3424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'jump'45'fault_3424 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-branch-at-fault
d_do'45'branch'45'at'45'fault_3438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'branch'45'at'45'fault_3438 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-test-fault
d_do'45'test'45'fault_3456 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'test'45'fault_3456 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-nz-fault
d_do'45'nz'45'fault_3476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'nz'45'fault_3476 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-ret-fault
d_do'45'ret'45'fault_3500 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'fault_3500 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-call-at-fault
d_do'45'call'45'at'45'fault_3524 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'at'45'fault_3524 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-call-code-fault
d_do'45'call'45'code'45'fault_3538 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'code'45'fault_3538 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.do-call-sv-fault
d_do'45'call'45'sv'45'fault_3570 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'sv'45'fault_3570 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.pop-fault
d_pop'45'fault_3602 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pop'45'fault_3602 = erased
-- Once.CCC.Machine.FlatLeft.FaultPres.flat-exec-instr-fault
d_flat'45'exec'45'instr'45'fault_3620 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'fault_3620 = erased

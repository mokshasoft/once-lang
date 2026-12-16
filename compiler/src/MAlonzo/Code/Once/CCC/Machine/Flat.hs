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

module MAlonzo.Code.Once.CCC.Machine.Flat where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.InstrSlot
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Type

-- Once.CCC.Machine.Flat.litOf
d_litOf_8 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Maybe Integer
d_litOf_8 = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropndLit_792
-- Once.CCC.Machine.Flat.litsOf
d_litsOf_10 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] ->
  Integer -> Maybe Integer
d_litsOf_10
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropndLits_802
-- Once.CCC.Machine.Flat.ioReg
d_ioReg_12 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
d_ioReg_12 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.ioOpnd
d_ioOpnd_14 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> Bool
d_ioOpnd_14 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v1
        -> coe d_ioReg_12 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v1 v2
        -> coe d_ioReg_12 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.isIn1
d_isIn1_24 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
d_isIn1_24 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.offIO
d_offIO_26 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] -> Bool
d_offIO_26 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22 (coe d_ioOpnd_14 (coe v1)))
             (coe d_offIO_26 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.rk-ok
d_rk'45'ok_32 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
d_rk'45'ok_32 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe d_offIO_26 (coe v1))
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22 (coe d_isIn1_24 (coe v2)))
      else coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.CCC.Machine.Flat.FlatMachine._.load-ok?
d_load'45'ok'63'_110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3656 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 -> Bool
d_load'45'ok'63'_110 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'ok'63'_6704 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine._.load-src
d_load'45'src_112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3656 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
d_load'45'src_112 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'src_6744 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine._.store-ok?
d_store'45'ok'63'_116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3648 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 -> Bool
d_store'45'ok'63'_116 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'ok'63'_6726
      (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine._.store-place
d_store'45'place_118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3648 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
d_store'45'place_118 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'place_6824 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine.FlatState
d_FlatState_120 a0 = ()
data T_FlatState_120
  = C_mkFlatFull_146 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
                     MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 Integer
                     [Integer] MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
                     (Maybe Integer)
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.floc
d_floc_134 ::
  T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
d_floc_134 v0
  = case coe v0 of
      C_mkFlatFull_146 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.falloc
d_falloc_136 ::
  T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
d_falloc_136 v0
  = case coe v0 of
      C_mkFlatFull_146 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.fpc
d_fpc_138 :: T_FlatState_120 -> Integer
d_fpc_138 v0
  = case coe v0 of
      C_mkFlatFull_146 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.fret
d_fret_140 :: T_FlatState_120 -> [Integer]
d_fret_140 v0
  = case coe v0 of
      C_mkFlatFull_146 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.fclosure
d_fclosure_142 ::
  T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_142 v0
  = case coe v0 of
      C_mkFlatFull_146 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.flink
d_flink_144 :: T_FlatState_120 -> Maybe Integer
d_flink_144 v0
  = case coe v0 of
      C_mkFlatFull_146 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.mkFlat
d_mkFlat_148 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  Integer -> T_FlatState_120
d_mkFlat_148 v0 v1 v2
  = coe
      C_mkFlatFull_146 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70
         (coe (0 :: Integer)))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.CCC.Machine.Flat.FlatMachine.sv-is-zero
d_sv'45'is'45'zero_156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
d_sv'45'is'45'zero_156 ~v0 v1 = du_sv'45'is'45'zero_156 v1
du_sv'45'is'45'zero_156 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
du_sv'45'is'45'zero_156 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v1
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             _ -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.tag-zf
d_tag'45'zf_158 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
d_tag'45'zf_158 ~v0 v1 = du_tag'45'zf_158 v1
du_tag'45'zf_158 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
du_tag'45'zf_158 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe du_sv'45'is'45'zero_156 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.flat-fault
d_flat'45'fault_162 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_FlatState_120 -> T_FlatState_120
d_flat'45'fault_162 ~v0 v1 = du_flat'45'fault_162 v1
du_flat'45'fault_162 :: T_FlatState_120 -> T_FlatState_120
du_flat'45'fault_162 v0
  = coe
      C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
            (coe d_floc_134 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
            (coe d_floc_134 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
            (coe d_floc_134 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
            (coe d_floc_134 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
            (coe d_floc_134 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
            (coe d_floc_134 (coe v0))))
      (coe d_falloc_136 (coe v0)) (coe d_fpc_138 (coe v0))
      (coe d_fret_140 (coe v0)) (coe d_fclosure_142 (coe v0))
      (coe d_flink_144 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.tag-test
d_tag'45'test_166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe Bool
d_tag'45'test_166 ~v0 v1 = du_tag'45'test_166 v1
du_tag'45'test_166 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe Bool
du_tag'45'test_166 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v2
               -> case coe v2 of
                    MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v3 v4
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v3
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v2
               -> case coe v2 of
                    0 -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                    _ -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v2 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.flat-read-at
d_flat'45'read'45'at_168 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_flat'45'read'45'at_168 ~v0 v1 v2
  = du_flat'45'read'45'at_168 v1 v2
du_flat'45'read'45'at_168 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_flat'45'read'45'at_168 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1636 (coe v0)
             (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.flat-read-tag
d_flat'45'read'45'tag_176 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_flat'45'read'45'tag_176 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1222
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1212 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe
         du_flat'45'read'45'at_168 (coe v2)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'gate_2716 (coe v0)
            (coe v1) (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.du_sv'45'as'45'loc_2384
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)))))
-- Once.CCC.Machine.Flat.FlatMachine.label-of?
d_label'45'of'63'_182 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_label'45'of'63'_182 ~v0 v1 = du_label'45'of'63'_182 v1
du_label'45'of'63'_182 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_label'45'of'63'_182 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3696 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3590 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.Flat.FlatMachine.fl-go
d_fl'45'go_186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'go_186 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v4 v5
        -> coe
             d_fl'45'at_188 (coe v0) (coe du_label'45'of'63'_182 (coe v4))
             (coe v5) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fl-at
d_fl'45'at_188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'at_188 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_fl'45'label'45'match_190 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v5)
                (coe v3))
             (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_fl'45'go_186 (coe v0) (coe v2) (coe v3)
             (coe addInt (coe (1 :: Integer)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fl-label-match
d_fl'45'label'45'match_190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'label'45'match_190 v0 v1 v2 v3 v4
  = if coe v1
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
      else coe
             d_fl'45'go_186 (coe v0) (coe v2) (coe v3)
             (coe addInt (coe (1 :: Integer)) (coe v4))
-- Once.CCC.Machine.Flat.FlatMachine.find-label
d_find'45'label_222 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'label_222 v0 v1 v2
  = coe
      d_fl'45'go_186 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
-- Once.CCC.Machine.Flat.FlatMachine.entry-of?
d_entry'45'of'63'_228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_entry'45'of'63'_228 ~v0 v1 = du_entry'45'of'63'_228 v1
du_entry'45'of'63'_228 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_entry'45'of'63'_228 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3696 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3598 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.Flat.FlatMachine.thunk-part
d_thunk'45'part_232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_thunk'45'part_232 ~v0 v1 = du_thunk'45'part_232 v1
du_thunk'45'part_232 ::
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_thunk'45'part_232 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.thunk-of?
d_thunk'45'of'63'_236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_thunk'45'of'63'_236 ~v0 v1 = du_thunk'45'of'63'_236 v1
du_thunk'45'of'63'_236 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_thunk'45'of'63'_236 v0
  = coe du_thunk'45'part_232 (coe du_entry'45'of'63'_228 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.entry→thunk
d_entry'8594'thunk_244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry'8594'thunk_244 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-go
d_ft'45'go_252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'go_252 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v4 v5
        -> coe
             d_ft'45'at_254 (coe v0) (coe du_entry'45'of'63'_228 (coe v4))
             (coe v5) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.ft-at
d_ft'45'at_254 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'at_254 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_ft'45'match_256 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7473'__136 (coe v5)
                (coe v3))
             (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_ft'45'go_252 (coe v0) (coe v2) (coe v3)
             (coe addInt (coe (1 :: Integer)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.ft-match
d_ft'45'match_256 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'match_256 v0 v1 v2 v3 v4
  = if coe v1
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
      else coe
             d_ft'45'go_252 (coe v0) (coe v2) (coe v3)
             (coe addInt (coe (1 :: Integer)) (coe v4))
-- Once.CCC.Machine.Flat.FlatMachine.find-entry
d_find'45'entry_288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe Integer
d_find'45'entry_288 v0 v1 v2
  = coe
      d_ft'45'go_252 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
-- Once.CCC.Machine.Flat.FlatMachine.find-thunk
d_find'45'thunk_294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'thunk_294 v0 v1 v2
  = coe
      d_find'45'entry_288 (coe v0) (coe v1)
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.find-fn
d_find'45'fn_300 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Maybe Integer
d_find'45'fn_300 v0 v1 v2
  = coe
      d_find'45'entry_288 (coe v0) (coe v1)
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.fetch
d_fetch_306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676
d_fetch_306 ~v0 v1 v2 = du_fetch_306 v1 v2
du_fetch_306 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676
du_fetch_306 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_fetch_306 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.ZfGuard
d_ZfGuard_314 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] -> ()
d_ZfGuard_314 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fetch-++-left
d_fetch'45''43''43''45'left_338 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45''43''43''45'left_338 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fetch-++-right
d_fetch'45''43''43''45'right_374 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45''43''43''45'right_374 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-go-++-miss
d_fl'45'go'45''43''43''45'miss_396 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'go'45''43''43''45'miss_396 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-at-++-miss
d_fl'45'at'45''43''43''45'miss_408 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'at'45''43''43''45'miss_408 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-match-++-miss
d_fl'45'match'45''43''43''45'miss_420 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'match'45''43''43''45'miss_420 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-go-++-miss
d_ft'45'go'45''43''43''45'miss_488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'go'45''43''43''45'miss_488 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-at-++-miss
d_ft'45'at'45''43''43''45'miss_500 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'at'45''43''43''45'miss_500 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-match-++-miss
d_ft'45'match'45''43''43''45'miss_512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'match'45''43''43''45'miss_512 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-go-prefix
d_ft'45'go'45'prefix_582 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'go'45'prefix_582 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-at-prefix
d_ft'45'at'45'prefix_596 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'at'45'prefix_596 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-match-prefix
d_ft'45'match'45'prefix_610 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'match'45'prefix_610 = erased
-- Once.CCC.Machine.Flat.FlatMachine.just-injℕ
d_just'45'injℕ_688 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'injℕ_688 = erased
-- Once.CCC.Machine.Flat.FlatMachine.thunk-of?-sound
d_thunk'45'of'63''45'sound_696 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thunk'45'of'63''45'sound_696 ~v0 v1 ~v2 ~v3
  = du_thunk'45'of'63''45'sound_696 v1
du_thunk'45'of'63''45'sound_696 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_thunk'45'of'63''45'sound_696 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3696 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3598 v2 v3
               -> coe
                    seq (coe v2)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.entry-of?-sound
d_entry'45'of'63''45'sound_710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entry'45'of'63''45'sound_710 ~v0 v1 ~v2 ~v3
  = du_entry'45'of'63''45'sound_710 v1
du_entry'45'of'63''45'sound_710 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_entry'45'of'63''45'sound_710 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3696 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3598 v2 v3
               -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.ft-go-sound
d_ft'45'go'45'sound_730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ft'45'go'45'sound_730 v0 v1 v2 v3 v4 ~v5
  = du_ft'45'go'45'sound_730 v0 v1 v2 v3 v4
du_ft'45'go'45'sound_730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ft'45'go'45'sound_730 v0 v1 v2 v3 v4
  = case coe v1 of
      (:) v5 v6
        -> coe
             du_go_760 (coe v0) (coe v5) (coe v6) (coe v2) (coe v3) (coe v4)
             (coe du_entry'45'of'63'_228 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_760 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_760 v0 v1 v2 v3 v4 v5 ~v6 v7 ~v8
  = du_go_760 v0 v1 v2 v3 v4 v5 v7
du_go_760 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_760 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_go'45'm_770 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5)
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7473'__136 (coe v7)
                (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_ft'45'go'45'sound_730 (coe v0) (coe v2) (coe v3)
                      (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_ft'45'go'45'sound_730 (coe v0) (coe v2) (coe v3)
                         (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v5)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go-m
d_go'45'm_770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go'45'm_770 v0 v1 v2 v3 v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_go'45'm_770 v0 v1 v2 v3 v4 v5 v8
du_go'45'm_770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go'45'm_770 v0 v1 v2 v3 v4 v5 v6
  = if coe v6
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe du_ts_782 (coe v1)))
                   erased))
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_ft'45'go'45'sound_730 (coe v0) (coe v2) (coe v3)
                      (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_ft'45'go'45'sound_730 (coe v0) (coe v2) (coe v3)
                         (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v5)))))
-- Once.CCC.Machine.Flat.FlatMachine._._.ts
d_ts_782 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ts_782 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 = du_ts_782 v1
du_ts_782 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ts_782 v0 = coe du_entry'45'of'63''45'sound_710 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine._._.acc≡j
d_acc'8801'j_784 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_acc'8801'j_784 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.j≡
d_j'8801'_790 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_j'8801'_790 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.fe
d_fe_792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_792 = erased
-- Once.CCC.Machine.Flat.FlatMachine.label-of?-sound
d_label'45'of'63''45'sound_822 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_label'45'of'63''45'sound_822 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-go-sound
d_fl'45'go'45'sound_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fl'45'go'45'sound_838 v0 v1 v2 v3 v4 ~v5
  = du_fl'45'go'45'sound_838 v0 v1 v2 v3 v4
du_fl'45'go'45'sound_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fl'45'go'45'sound_838 v0 v1 v2 v3 v4
  = case coe v1 of
      (:) v5 v6
        -> coe
             du_go_866 (coe v0) (coe v6) (coe v2) (coe v3) (coe v4)
             (coe du_label'45'of'63'_182 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_866 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_866 v0 ~v1 v2 v3 v4 v5 ~v6 v7 ~v8
  = du_go_866 v0 v2 v3 v4 v5 v7
du_go_866 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_866 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_go'45'm_874 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v6)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_fl'45'go'45'sound_838 (coe v0) (coe v1) (coe v2)
                      (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_fl'45'go'45'sound_838 (coe v0) (coe v1) (coe v2)
                         (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go-m
d_go'45'm_874 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go'45'm_874 v0 ~v1 v2 v3 v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_go'45'm_874 v0 v2 v3 v4 v5 v8
du_go'45'm_874 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go'45'm_874 v0 v1 v2 v3 v4 v5
  = if coe v5
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_fl'45'go'45'sound_838 (coe v0) (coe v1) (coe v2)
                      (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_fl'45'go'45'sound_838 (coe v0) (coe v1) (coe v2)
                         (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4)))))
-- Once.CCC.Machine.Flat.FlatMachine._._.acc≡j
d_acc'8801'j_886 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_acc'8801'j_886 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.j≡
d_j'8801'_892 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_j'8801'_892 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.fe
d_fe_894 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_894 = erased
-- Once.CCC.Machine.Flat.FlatMachine.find-label-sound
d_find'45'label'45'sound_926 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'label'45'sound_926 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.r
d_r_940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r_940 v0 v1 v2 v3 ~v4 = du_r_940 v0 v1 v2 v3
du_r_940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_r_940 v0 v1 v2 v3
  = coe
      du_fl'45'go'45'sound_838 (coe v0) (coe v1) (coe v2)
      (coe (0 :: Integer)) (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine._.d
d_d_942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_d_942 v0 v1 v2 v3 ~v4 = du_d_942 v0 v1 v2 v3
du_d_942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Integer
du_d_942 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe du_r_940 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine._.j≡d
d_j'8801'd_944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_j'8801'd_944 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.fe
d_fe_946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_946 = erased
-- Once.CCC.Machine.Flat.FlatMachine.find-entry-sound
d_find'45'entry'45'sound_958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_find'45'entry'45'sound_958 v0 v1 v2 v3 ~v4
  = du_find'45'entry'45'sound_958 v0 v1 v2 v3
du_find'45'entry'45'sound_958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_find'45'entry'45'sound_958 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_b_978 (coe v0) (coe v1) (coe v2) (coe v3)) erased
-- Once.CCC.Machine.Flat.FlatMachine._.r
d_r_972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r_972 v0 v1 v2 v3 ~v4 = du_r_972 v0 v1 v2 v3
du_r_972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_r_972 v0 v1 v2 v3
  = coe
      du_ft'45'go'45'sound_730 (coe v0) (coe v1) (coe v2)
      (coe (0 :: Integer)) (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine._.d
d_d_974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_d_974 v0 v1 v2 v3 ~v4 = du_d_974 v0 v1 v2 v3
du_d_974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer -> Integer
du_d_974 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe du_r_972 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine._.j≡d
d_j'8801'd_976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_j'8801'd_976 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.b
d_b_978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_b_978 v0 v1 v2 v3 ~v4 = du_b_978 v0 v1 v2 v3
du_b_978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer -> Integer
du_b_978 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_r_972 (coe v0) (coe v1) (coe v2) (coe v3))))
-- Once.CCC.Machine.Flat.FlatMachine._.fe
d_fe_980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_980 = erased
-- Once.CCC.Machine.Flat.FlatMachine.find-thunk-sound
d_find'45'thunk'45'sound_992 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_find'45'thunk'45'sound_992 v0 v1 v2 v3 v4
  = coe
      du_find'45'entry'45'sound_958 (coe v0) (coe v1)
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2)) v3
-- Once.CCC.Machine.Flat.FlatMachine.do-jump
d_do'45'jump_998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> T_FlatState_120 -> T_FlatState_120
d_do'45'jump_998 ~v0 v1 = du_do'45'jump_998 v1
du_do'45'jump_998 ::
  Maybe Integer -> T_FlatState_120 -> T_FlatState_120
du_do'45'jump_998 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             (\ v2 ->
                coe
                  C_mkFlatFull_146 (coe d_floc_134 (coe v2))
                  (coe d_falloc_136 (coe v2)) (coe v1) (coe d_fret_140 (coe v2))
                  (coe d_fclosure_142 (coe v2)) (coe d_flink_144 (coe v2)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v1 ->
                coe
                  C_mkFlatFull_146
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                        (coe d_floc_134 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                        (coe d_floc_134 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                        (coe d_floc_134 (coe v1)))
                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                        (coe d_floc_134 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                        (coe d_floc_134 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066
                        (coe d_floc_134 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                        (coe d_floc_134 (coe v1))))
                  (coe d_falloc_136 (coe v1)) (coe d_fpc_138 (coe v1))
                  (coe d_fret_140 (coe v1)) (coe d_fclosure_142 (coe v1))
                  (coe d_flink_144 (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-branch-at
d_do'45'branch'45'at_1006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Maybe Integer -> T_FlatState_120 -> T_FlatState_120
d_do'45'branch'45'at_1006 ~v0 v1 = du_do'45'branch'45'at_1006 v1
du_do'45'branch'45'at_1006 ::
  Bool -> Maybe Integer -> T_FlatState_120 -> T_FlatState_120
du_do'45'branch'45'at_1006 v0
  = if coe v0
      then coe (\ v1 v2 -> coe du_do'45'jump_998 v1 v2)
      else coe
             (\ v1 v2 ->
                coe
                  C_mkFlatFull_146 (coe d_floc_134 (coe v2))
                  (coe d_falloc_136 (coe v2))
                  (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
                  (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
                  (coe d_flink_144 (coe v2)))
-- Once.CCC.Machine.Flat.FlatMachine.do-branch
d_do'45'branch_1014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'branch_1014 v0 v1 v2 v3 v4
  = coe
      du_do'45'branch'45'at_1006 v1
      (d_find'45'label_222 (coe v0) (coe v3) (coe v2)) v4
-- Once.CCC.Machine.Flat.FlatMachine.polar
d_polar_1024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Maybe Bool -> Maybe Bool
d_polar_1024 ~v0 v1 v2 = du_polar_1024 v1 v2
du_polar_1024 :: Bool -> Maybe Bool -> Maybe Bool
du_polar_1024 v0 v1
  = if coe v0
      then coe v1
      else (case coe v1 of
              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
                -> coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v2))
              MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.Flat.FlatMachine.do-branch-test
d_do'45'branch'45'test_1030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'branch'45'test_1030 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_do'45'branch_1014 (coe v0) (coe v5) (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_flat'45'fault_162 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.in-frame
d_in'45'frame_1046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
d_in'45'frame_1046 ~v0 v1 v2 = du_in'45'frame_1046 v1 v2
du_in'45'frame_1046 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
du_in'45'frame_1046 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             ltInt (coe v2)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.slot-ok
d_slot'45'ok_1054 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
d_slot'45'ok_1054 ~v0 v1 v2 = du_slot'45'ok_1054 v1 v2
du_slot'45'ok_1054 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
du_slot'45'ok_1054 v0 v1
  = coe
      du_in'45'frame_1046
      (coe
         MAlonzo.Code.Once.CCC.Machine.InstrSlot.d_slot'45'of_18 (coe v0))
      (coe v1)
-- Once.CCC.Machine.Flat.FlatMachine.block-base?
d_block'45'base'63'_1060 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
d_block'45'base'63'_1060 ~v0 v1 v2 v3
  = du_block'45'base'63'_1060 v1 v2 v3
du_block'45'base'63'_1060 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
du_block'45'base'63'_1060 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_baseOk_5446 (coe v0)
      (coe v1) (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.present
d_present_1070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> Maybe AgdaAny -> Bool
d_present_1070 ~v0 ~v1 v2 = du_present_1070 v2
du_present_1070 :: Maybe AgdaAny -> Bool
du_present_1070 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.opnds-gated
d_opnds'45'gated_1072 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] -> Bool
d_opnds'45'gated_1072 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v6
               -> coe d_opnds'45'gated_1072 (coe v0) (coe v1) (coe v2) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe
                       du_present_1070
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'gate_2716 (coe v0)
                          (coe v1) (coe v7)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.du_sv'45'as'45'loc_2384
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                                (coe v6)))))
                    (coe d_opnds'45'gated_1072 (coe v0) (coe v1) (coe v2) (coe v5))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v6
               -> coe d_opnds'45'gated_1072 (coe v0) (coe v1) (coe v2) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.opnds-fit
d_opnds'45'fit_1104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] -> Bool
d_opnds'45'fit_1104 ~v0 = du_opnds'45'fit_1104
du_opnds'45'fit_1104 ::
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] -> Bool
du_opnds'45'fit_1104
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropnds'45'fit_816
-- Once.CCC.Machine.Flat.FlatMachine.reg-test
d_reg'45'test_1106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Cond_834 -> Maybe Bool
d_reg'45'test_1106 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_836 v4
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1222
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1212 (coe v0) (coe v2)
                (coe v4))
             (coe
                du_tag'45'test_166
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                      (coe v4))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_838 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1222
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   d_opnds'45'gated_1072 (coe v0) (coe v1) (coe v2)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                (coe
                   du_opnds'45'fit_1104
                   (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'memop_160 (coe v0))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_cmpTest_1256 (coe v0)
                (coe v4)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1222
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1212 (coe v0) (coe v2)
                      (coe v5))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                         (coe v5))))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1230 (coe v0)
                   (coe v2) (coe v6)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'zf_840 v4
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.d_zfTest_1272 (coe v0)
             (coe v2) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.z-dom
d_z'45'dom_1130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
d_z'45'dom_1130 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v2 v3 v4
        -> case coe v3 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_sv'45'word_946 (coe v0)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                       (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v3) (coe v4))
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.free-ok
d_free'45'ok_1134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
d_free'45'ok_1134 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3692 v5 v6
           -> coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_regIn_1200 (coe v0) (coe v5)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3694 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_844
                  -> coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_nz'45'gate_954 (coe v0)
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_846
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_out'45'ok_154
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2)))
                       (coe
                          d_z'45'dom_1130 (coe v0)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.d_output_146
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_854 v6 v7 v8 v9 v10
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe d_opnds'45'gated_1072 (coe v0) (coe v3) (coe v2) (coe v9))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             du_present_1070
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.du_decodeM_1304 (coe v6)
                                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v8))
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWords_1290 (coe v0)
                                   (coe v2) (coe v9))))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.d_regIn_1200 (coe v0)
                                (coe v10))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                (coe
                                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rsig_152 v0 v6 v7 v8
                                   (coe d_litsOf_10 v9))
                                (coe
                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                   (coe
                                      du_opnds'45'fit_1104
                                      (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'memop_160
                                         (coe v0))
                                      v9)
                                   (coe
                                      d_rk'45'ok_32
                                      (coe
                                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rkill_158 v0
                                         v6 v7 v8 (coe d_litsOf_10 v9))
                                      (coe v9) (coe v10))))))
                _ -> coe v4
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3698 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_block'45'base'63'_1060 (coe v5)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                   (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'ok_202
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3702 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_block'45'base'63'_1060 (coe v5)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe v3))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_block'45'base'63'_1060 (coe v5)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                      (coe v3))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'ok_202
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'ok_202
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3704 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_858 v6 v7
                  -> coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_regIn_1200 (coe v0) (coe v6)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_860 v6 v7
                  -> coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'ok_202
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                       (coe v6)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_862 v6 v7
                  -> coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_regIn_1200 (coe v0) (coe v6)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.CCC.Machine.Flat.FlatMachine.gate-at
d_gate'45'at_1198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
d_gate'45'at_1198 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             ltInt (coe v5)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe d_free'45'ok_1134 (coe v0) (coe v2) (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.gate-ok
d_gate'45'ok_1214 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 -> Bool
d_gate'45'ok_1214 v0 v1 v2 v3
  = coe
      d_gate'45'at_1198 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.InstrSlot.d_slot'45'of_18 (coe v1))
      (coe v1) (coe v2) (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine.straight-go
d_straight'45'go_1222 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> T_FlatState_120
d_straight'45'go_1222 v0 v1 v2
  = coe
      C_mkFlatFull_146
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6852
            (coe v0) (coe v1) (coe d_floc_134 (coe v2))
            (coe d_falloc_136 (coe v2))))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6852
            (coe v0) (coe v1) (coe d_floc_134 (coe v2))
            (coe d_falloc_136 (coe v2))))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
      (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
      (coe d_flink_144 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.straight-at
d_straight'45'at_1228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> T_FlatState_120
d_straight'45'at_1228 v0 v1 v2 v3
  = if coe v1
      then coe d_straight'45'go_1222 (coe v0) (coe v2) (coe v3)
      else coe du_flat'45'fault_162 (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine.flat-step-straight
d_flat'45'step'45'straight_1238 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> T_FlatState_120
d_flat'45'step'45'straight_1238 v0 v1 v2
  = coe
      d_straight'45'at_1228 (coe v0)
      (coe
         d_gate'45'ok_1214 (coe v0) (coe v1) (coe d_floc_134 (coe v2))
         (coe d_falloc_136 (coe v2)))
      (coe v1) (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.straight-keeps
d_straight'45'keeps_1250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_120 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> AgdaAny -> AgdaAny -> AgdaAny
d_straight'45'keeps_1250 v0 ~v1 v2 v3 v4 v5
  = du_straight'45'keeps_1250 v0 v2 v3 v4 v5
du_straight'45'keeps_1250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> AgdaAny -> AgdaAny -> AgdaAny
du_straight'45'keeps_1250 v0 v1 v2 v3 v4
  = coe
      du_go_1268 (coe v3) (coe v4)
      (coe
         d_gate'45'ok_1214 (coe v0) (coe v1) (coe d_floc_134 (coe v2))
         (coe d_falloc_136 (coe v2)))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1268 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_120 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> AgdaAny -> AgdaAny -> Bool -> AgdaAny
d_go_1268 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_go_1268 v4 v5 v6
du_go_1268 :: AgdaAny -> AgdaAny -> Bool -> AgdaAny
du_go_1268 v0 v1 v2 = if coe v2 then coe v0 else coe v1
-- Once.CCC.Machine.Flat.FlatMachine.flink-straight
d_flink'45'straight_1274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'straight_1274 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fret-straight
d_fret'45'straight_1286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fret'45'straight_1286 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fclosure-straight
d_fclosure'45'straight_1298 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fclosure'45'straight_1298 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-nz
d_do'45'nz_1306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'nz_1306 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v3
        -> coe
             du_flat'45'fault_162
             (coe
                C_mkFlatFull_146 (coe d_floc_134 (coe v2))
                (coe d_falloc_136 (coe v2))
                (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
                (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
                (coe d_flink_144 (coe v2)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v3
        -> coe
             du_flat'45'fault_162
             (coe
                C_mkFlatFull_146 (coe d_floc_134 (coe v2))
                (coe d_falloc_136 (coe v2))
                (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
                (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
                (coe d_flink_144 (coe v2)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v3 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    d_flat'45'step'45'straight_1238 (coe v0)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3694
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_844))
                    (coe v2)
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe
                    du_flat'45'fault_162
                    (coe
                       C_mkFlatFull_146 (coe d_floc_134 (coe v2))
                       (coe d_falloc_136 (coe v2))
                       (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
                       (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
                       (coe d_flink_144 (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v3
        -> coe
             du_flat'45'fault_162
             (coe
                C_mkFlatFull_146 (coe d_floc_134 (coe v2))
                (coe d_falloc_136 (coe v2))
                (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
                (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
                (coe d_flink_144 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.enter-frame
d_enter'45'frame_1318 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
d_enter'45'frame_1318 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1560
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
            (coe v2))
         v1)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
               (coe v2))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
               (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1548
            (coe v2)))
      (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1552 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1554
         (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1556 (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1558 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.enter-call
d_enter'45'call_1324 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
d_enter'45'call_1324 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1560
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
            (coe v1))
         (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
               (coe v1))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
               (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1548
            (coe v1)))
      (coe (0 :: Integer))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1552 (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1554
         (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1556 (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1558 (coe v1))
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-aux
d_leave'45'frame'45'aux_1328 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
d_leave'45'frame'45'aux_1328 ~v0 v1
  = du_leave'45'frame'45'aux_1328 v1
du_leave'45'frame'45'aux_1328 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
du_leave'45'frame'45'aux_1328 v0
  = case coe v0 of
      [] -> coe (\ v1 -> v1)
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    (\ v5 ->
                       coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1560 (coe v3)
                         (coe v2) (coe v4)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1552 (coe v5))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1554
                            (coe v5))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1556 (coe v5))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1558 (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame
d_leave'45'frame_1340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
d_leave'45'frame_1340 ~v0 v1 = du_leave'45'frame_1340 v1
du_leave'45'frame_1340 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
du_leave'45'frame_1340 v0
  = coe
      du_leave'45'frame'45'aux_1328
      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1548
         (coe v0))
      v0
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-slots-[]
d_leave'45'frame'45'slots'45''91''93'_1346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'slots'45''91''93'_1346 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-slots-∷
d_leave'45'frame'45'slots'45''8759'_1364 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  AgdaAny ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'slots'45''8759'_1364 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-saved-[]
d_leave'45'frame'45'saved'45''91''93'_1382 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'saved'45''91''93'_1382 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1394 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1394 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.absurd
d_absurd_1410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  () -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_absurd_1410 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_absurd_1410
du_absurd_1410 :: AgdaAny
du_absurd_1410 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-saved-∷
d_leave'45'frame'45'saved'45''8759'_1420 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  AgdaAny ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'saved'45''8759'_1420 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-next-slot
d_leave'45'frame'45'next'45'slot_1438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'next'45'slot_1438 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1448 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-heap-ref
d_leave'45'frame'45'heap'45'ref_1458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'heap'45'ref_1458 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1468 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-block-size
d_leave'45'frame'45'block'45'size_1478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'block'45'size_1478 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1488 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flat-step-frame
d_flat'45'step'45'frame_1496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416) ->
  T_FlatState_120 -> T_FlatState_120
d_flat'45'step'45'frame_1496 v0 v1 v2 v3
  = coe
      C_mkFlatFull_146
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6852
            (coe v0) (coe v1) (coe d_floc_134 (coe v3))
            (coe d_falloc_136 (coe v3))))
      (coe
         v2
         (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6852
               (coe v0) (coe v1) (coe d_floc_134 (coe v3))
               (coe d_falloc_136 (coe v3)))))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v3)))
      (coe d_fret_140 (coe v3)) (coe d_fclosure_142 (coe v3))
      (coe d_flink_144 (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine.ret-land
d_ret'45'land_1504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Integer -> [Integer] -> T_FlatState_120 -> T_FlatState_120
d_ret'45'land_1504 ~v0 v1 = du_ret'45'land_1504 v1
du_ret'45'land_1504 ::
  Bool -> Integer -> [Integer] -> T_FlatState_120 -> T_FlatState_120
du_ret'45'land_1504 v0
  = if coe v0
      then coe
             (\ v1 v2 v3 ->
                coe
                  C_mkFlatFull_146 (coe d_floc_134 (coe v3))
                  (coe du_leave'45'frame_1340 (coe d_falloc_136 (coe v3))) (coe v1)
                  (coe v2) (coe d_fclosure_142 (coe v3)) (coe d_flink_144 (coe v3)))
      else coe (\ v1 v2 v3 -> coe du_flat'45'fault_162 (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine.do-ret
d_do'45'ret_1518 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> [Integer] -> T_FlatState_120 -> T_FlatState_120
d_do'45'ret_1518 ~v0 v1 v2 v3 = du_do'45'ret_1518 v1 v2 v3
du_do'45'ret_1518 ::
  Integer -> [Integer] -> T_FlatState_120 -> T_FlatState_120
du_do'45'ret_1518 v0 v1 v2
  = case coe v1 of
      [] -> coe du_flat'45'fault_162 (coe v2)
      (:) v3 v4
        -> coe
             du_ret'45'land_1504
             (eqInt
                (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                   (coe d_falloc_136 (coe v2))))
             v3 v4 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.≡ᵇ-self
d_'8801''7495''45'self_1534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'self_1534 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ret-pass
d_ret'45'pass_1546 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ret'45'pass_1546 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ret-fault-[]
d_ret'45'fault'45''91''93'_1574 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ret'45'fault'45''91''93'_1574 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-keeps
d_do'45'ret'45'keeps_1598 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_120 -> ()) ->
  Integer ->
  [Integer] ->
  T_FlatState_120 ->
  AgdaAny ->
  (Integer ->
   [Integer] ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny
d_do'45'ret'45'keeps_1598 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_do'45'ret'45'keeps_1598 v2 v3 v4 v5 v6
du_do'45'ret'45'keeps_1598 ::
  Integer ->
  [Integer] ->
  T_FlatState_120 ->
  AgdaAny ->
  (Integer ->
   [Integer] ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny
du_do'45'ret'45'keeps_1598 v0 v1 v2 v3 v4
  = case coe v1 of
      [] -> coe v3
      (:) v5 v6
        -> coe
             du_to_1630 (coe v5) (coe v6) (coe v3) (coe v4)
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                   (coe d_falloc_136 (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.to
d_to_1630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_120 -> ()) ->
  Integer ->
  Integer ->
  [Integer] ->
  T_FlatState_120 ->
  AgdaAny ->
  (Integer ->
   [Integer] ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_to_1630 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8 ~v9
  = du_to_1630 v3 v4 v6 v7 v8
du_to_1630 ::
  Integer ->
  [Integer] ->
  AgdaAny ->
  (Integer ->
   [Integer] ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Bool -> AgdaAny
du_to_1630 v0 v1 v2 v3 v4
  = if coe v4 then coe v3 v0 v1 erased erased else coe v2
-- Once.CCC.Machine.Flat.FlatMachine.RetPost
d_RetPost_1638 a0 a1 a2 = ()
data T_RetPost_1638
  = C_rp'45'fault_1644 | C_rp'45'ret_1650 Integer [Integer]
-- Once.CCC.Machine.Flat.FlatMachine.retView
d_retView_1656 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_120 -> T_RetPost_1638
d_retView_1656 ~v0 v1 v2 = du_retView_1656 v1 v2
du_retView_1656 :: Integer -> T_FlatState_120 -> T_RetPost_1638
du_retView_1656 v0 v1
  = coe du_go_1668 (coe v0) (coe v1) (coe d_fret_140 (coe v1))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_RetPost_1638
d_go_1668 ~v0 v1 v2 v3 ~v4 = du_go_1668 v1 v2 v3
du_go_1668 ::
  Integer -> T_FlatState_120 -> [Integer] -> T_RetPost_1638
du_go_1668 v0 v1 v2
  = case coe v2 of
      [] -> coe C_rp'45'fault_1644
      (:) v3 v4
        -> coe
             du_gate_1684 (coe v3) (coe v4)
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                   (coe d_falloc_136 (coe v1))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._._.gate
d_gate_1684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_RetPost_1638
d_gate_1684 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 ~v7 = du_gate_1684 v3 v4 v6
du_gate_1684 :: Integer -> [Integer] -> Bool -> T_RetPost_1638
du_gate_1684 v0 v1 v2
  = if coe v2
      then coe C_rp'45'ret_1650 v0 v1
      else coe C_rp'45'fault_1644
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-pc-[]
d_do'45'ret'45'pc'45''91''93'_1700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'pc'45''91''93'_1700 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-pc-∷
d_do'45'ret'45'pc'45''8759'_1716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'pc'45''8759'_1716 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-fret-[]
d_do'45'ret'45'fret'45''91''93'_1734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'fret'45''91''93'_1734 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-fret-∷
d_do'45'ret'45'fret'45''8759'_1750 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'fret'45''8759'_1750 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-alloc
d_do'45'ret'45'alloc_1772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'alloc_1772 = erased
-- Once.CCC.Machine.Flat.FlatMachine.grow-frame
d_grow'45'frame_1786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
d_grow'45'frame_1786 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1560
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
            (coe v2))
         v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1548
         (coe v2))
      (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1552 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1554
         (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1556 (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1558 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.do-thunk
d_do'45'thunk_1792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_120 -> T_FlatState_120
d_do'45'thunk_1792 v0 v1 v2
  = coe
      C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
            (coe d_floc_134 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_1692 (coe v0)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
               (coe d_floc_134 (coe v2)))
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
               (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
                  (coe d_falloc_136 (coe v2)))
               v1)
            (coe v1))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
            (coe d_floc_134 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1060
            (coe d_floc_134 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
            (coe d_floc_134 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
            (coe d_floc_134 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066
            (coe d_floc_134 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
            (coe d_floc_134 (coe v2))))
      (coe
         d_grow'45'frame_1786 (coe v0) (coe v1) (coe d_falloc_136 (coe v2)))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
      (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.CCC.Machine.Flat.FlatMachine.flat-halt
d_flat'45'halt_1798 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_FlatState_120 -> T_FlatState_120
d_flat'45'halt_1798 ~v0 v1 = du_flat'45'halt_1798 v1
du_flat'45'halt_1798 :: T_FlatState_120 -> T_FlatState_120
du_flat'45'halt_1798 v0
  = coe
      C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
            (coe d_floc_134 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
            (coe d_floc_134 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
            (coe d_floc_134 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
            (coe d_floc_134 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
            (coe d_floc_134 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066
            (coe d_floc_134 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
            (coe d_floc_134 (coe v0))))
      (coe d_falloc_136 (coe v0)) (coe d_fpc_138 (coe v0))
      (coe d_fret_140 (coe v0)) (coe d_fclosure_142 (coe v0))
      (coe d_flink_144 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.do-call-at
d_do'45'call'45'at_1802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> T_FlatState_120 -> T_FlatState_120
d_do'45'call'45'at_1802 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkFlatFull_146 (coe d_floc_134 (coe v3))
                  (coe d_enter'45'call_1324 (coe v0) (coe d_falloc_136 (coe v3)))
                  (coe v2)
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v3)))
                     (coe d_fret_140 (coe v3)))
                  (coe d_fclosure_142 (coe v3))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v3)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe (\ v2 -> coe du_flat'45'fault_162 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-call-code
d_do'45'call'45'code_1810 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'call'45'code_1810 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v5
               -> coe du_flat'45'fault_162 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v5
               -> coe du_flat'45'fault_162 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v5 v6 v7
               -> coe du_flat'45'fault_162 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v5
               -> coe
                    d_do'45'call'45'at_1802 v0
                    (d_find'45'thunk_294 (coe v0) (coe v1) (coe v5)) v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_flat'45'fault_162 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-call-sv
d_do'45'call'45'sv_1834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'call'45'sv_1834 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe du_flat'45'fault_162 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5
               -> coe
                    d_do'45'call'45'code_1810 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                       (d_floc_134 (coe v3))
                       (MAlonzo.Code.Once.Memory.HeapAddress.d_sucHL_84 (coe v5)))
                    (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v4
        -> coe du_flat'45'fault_162 (coe v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
        -> coe du_flat'45'fault_162 (coe v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v4
        -> coe du_flat'45'fault_162 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-call
d_do'45'call_1858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'call_1858 v0 v1 v2
  = coe
      d_do'45'call'45'sv_1834 (coe v0) (coe v1)
      (coe d_fclosure_142 (coe v2)) (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.CallPost
d_CallPost_1868 a0 a1 a2 = ()
data T_CallPost_1868
  = C_cp'45'fault_1874 |
    C_cp'45'enter_1882 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 Integer
                       MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
-- Once.CCC.Machine.Flat.FlatMachine.callView
d_callView_1888 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> T_CallPost_1868
d_callView_1888 v0 v1 v2
  = coe
      du_go'45'sv_1996 (coe v0) (coe v1) (coe v2)
      (coe d_fclosure_142 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine._.go-at
d_go'45'at_1904 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  Maybe Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CallPost_1868
d_go'45'at_1904 ~v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7 ~v8
  = du_go'45'at_1904 v3 v4 v5
du_go'45'at_1904 ::
  Maybe Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_CallPost_1868
du_go'45'at_1904 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe C_cp'45'enter_1882 v2 v3 v1
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_cp'45'fault_1874
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go-code
d_go'45'code_1944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CallPost_1868
d_go'45'code_1944 v0 v1 ~v2 v3 v4 ~v5 ~v6
  = du_go'45'code_1944 v0 v1 v3 v4
du_go'45'code_1944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_CallPost_1868
du_go'45'code_1944 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v5
               -> coe C_cp'45'fault_1874
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v5
               -> coe C_cp'45'fault_1874
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v5 v6 v7
               -> coe C_cp'45'fault_1874
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v5
               -> coe
                    du_go'45'at_1904
                    (coe d_find'45'thunk_294 (coe v0) (coe v1) (coe v5)) (coe v3)
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_cp'45'fault_1874
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go-sv
d_go'45'sv_1996 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CallPost_1868
d_go'45'sv_1996 v0 v1 v2 v3 ~v4 = du_go'45'sv_1996 v0 v1 v2 v3
du_go'45'sv_1996 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_CallPost_1868
du_go'45'sv_1996 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe C_cp'45'fault_1874
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5
               -> coe
                    du_go'45'code_1944 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                       (d_floc_134 (coe v2))
                       (MAlonzo.Code.Once.Memory.HeapAddress.d_sucHL_84 (coe v5)))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v4
        -> coe C_cp'45'fault_1874
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
        -> coe C_cp'45'fault_1874
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v4
        -> coe C_cp'45'fault_1874
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fault≢
d_fault'8802'_2020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_fault'8802'_2020 = erased
-- Once.CCC.Machine.Flat.FlatMachine.call-ok
d_call'45'ok_2032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_call'45'ok_2032 v0 v1 v2 ~v3 = du_call'45'ok_2032 v0 v1 v2
du_call'45'ok_2032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_call'45'ok_2032 v0 v1 v2
  = coe du_go_2050 (coe d_callView_1888 (coe v0) (coe v1) (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_2050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_CallPost_1868 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_2050 ~v0 ~v1 ~v2 ~v3 v4 = du_go_2050 v4
du_go_2050 ::
  T_CallPost_1868 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_2050 v0
  = case coe v0 of
      C_cp'45'fault_1874
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      C_cp'45'enter_1882 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.ret-ok
d_ret'45'ok_2078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ret'45'ok_2078 ~v0 v1 v2 ~v3 = du_ret'45'ok_2078 v1 v2
du_ret'45'ok_2078 ::
  Integer ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ret'45'ok_2078 v0 v1
  = coe du_go_2094 (coe du_retView_1656 (coe v0) (coe v1))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_2094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_RetPost_1638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_2094 ~v0 ~v1 ~v2 ~v3 v4 = du_go_2094 v4
du_go_2094 ::
  T_RetPost_1638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_2094 v0
  = case coe v0 of
      C_rp'45'fault_1644
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      C_rp'45'ret_1650 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased))
             erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.straight-pass
d_straight'45'pass_2112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_straight'45'pass_2112 = erased
-- Once.CCC.Machine.Flat.FlatMachine.load-go
d_load'45'go_2128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3656 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'go_2128 = erased
-- Once.CCC.Machine.Flat.FlatMachine.store-go
d_store'45'go_2146 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3648 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'go_2146 = erased
-- Once.CCC.Machine.Flat.FlatMachine.straight-ok
d_straight'45'ok_2162 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_straight'45'ok_2162 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_2176 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_2176 = erased
-- Once.CCC.Machine.Flat.FlatMachine.slot-in
d_slot'45'in_2192 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'in_2192 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6
  = du_slot'45'in_2192 v4
du_slot'45'in_2192 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'in_2192 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
      (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine.slot-ok-in
d_slot'45'ok'45'in_2216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'ok'45'in_2216 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.T-true
d_T'45'true_2236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_T'45'true_2236 = erased
-- Once.CCC.Machine.Flat.FlatMachine.StraightPost
d_StraightPost_2244 a0 a1 a2 = ()
data T_StraightPost_2244 = C_sp'45'fault_2250 | C_sp'45'go_2252
-- Once.CCC.Machine.Flat.FlatMachine.straightView
d_straightView_2258 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 -> T_StraightPost_2244
d_straightView_2258 v0 v1 v2
  = coe
      du_go_2270
      (coe
         d_gate'45'ok_1214 (coe v0) (coe v1) (coe d_floc_134 (coe v2))
         (coe d_falloc_136 (coe v2)))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_2270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_StraightPost_2244
d_go_2270 ~v0 ~v1 ~v2 v3 ~v4 = du_go_2270 v3
du_go_2270 :: Bool -> T_StraightPost_2244
du_go_2270 v0
  = if coe v0 then coe C_sp'45'go_2252 else coe C_sp'45'fault_2250
-- Once.CCC.Machine.Flat.FlatMachine.do-save-closure
d_do'45'save'45'closure_2278 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'save'45'closure_2278 ~v0 v1
  = du_do'45'save'45'closure_2278 v1
du_do'45'save'45'closure_2278 :: T_FlatState_120 -> T_FlatState_120
du_do'45'save'45'closure_2278 v0
  = coe
      C_mkFlatFull_146 (coe d_floc_134 (coe v0))
      (coe d_falloc_136 (coe v0))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v0)))
      (coe d_fret_140 (coe v0))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
            (coe d_floc_134 (coe v0)))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe d_flink_144 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.save-closure-at
d_save'45'closure'45'at_2282 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> T_FlatState_120 -> T_FlatState_120
d_save'45'closure'45'at_2282 ~v0 v1 v2
  = du_save'45'closure'45'at_2282 v1 v2
du_save'45'closure'45'at_2282 ::
  Bool -> T_FlatState_120 -> T_FlatState_120
du_save'45'closure'45'at_2282 v0 v1
  = if coe v0
      then coe du_do'45'save'45'closure_2278 (coe v1)
      else coe
             du_flat'45'fault_162
             (coe
                C_mkFlatFull_146 (coe d_floc_134 (coe v1))
                (coe d_falloc_136 (coe v1))
                (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v1)))
                (coe d_fret_140 (coe v1)) (coe d_fclosure_142 (coe v1))
                (coe d_flink_144 (coe v1)))
-- Once.CCC.Machine.Flat.FlatMachine.save-keeps
d_save'45'keeps_2294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_120 -> ()) ->
  Bool -> T_FlatState_120 -> AgdaAny -> AgdaAny -> AgdaAny
d_save'45'keeps_2294 ~v0 ~v1 v2 ~v3 v4 v5
  = du_save'45'keeps_2294 v2 v4 v5
du_save'45'keeps_2294 :: Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_save'45'keeps_2294 v0 v1 v2 = if coe v0 then coe v1 else coe v2
-- Once.CCC.Machine.Flat.FlatMachine.push-mem
d_push'45'mem_2312 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
d_push'45'mem_2312 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLocToStack_1816
      (coe v0) (coe v3)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
         (coe v2))
      (coe (0 :: Integer)) (coe v1)
-- Once.CCC.Machine.Flat.FlatMachine.push-word
d_push'45'word_2320 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 -> T_FlatState_120
d_push'45'word_2320 v0 v1 v2
  = coe
      C_mkFlatFull_146
      (coe
         d_push'45'mem_2312 (coe v0) (coe v1)
         (coe
            d_enter'45'frame_1318 (coe v0) (coe (1 :: Integer))
            (coe d_falloc_136 (coe v2)))
         (coe d_floc_134 (coe v2)))
      (coe
         d_enter'45'frame_1318 (coe v0) (coe (1 :: Integer))
         (coe d_falloc_136 (coe v2)))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
      (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
      (coe d_flink_144 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.do-push
d_do'45'push_2326 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'push_2326 v0 v1 v2
  = coe
      d_push'45'word_2320 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
            (coe d_floc_134 (coe v2)))
         (coe v1))
      (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.push-if
d_push'45'if_2332 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 -> T_FlatState_120
d_push'45'if_2332 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> if coe v2
             then coe
                    (\ v3 v4 ->
                       coe
                         C_mkFlatFull_146 (coe d_floc_134 (coe v4))
                         (coe d_falloc_136 (coe v4))
                         (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v4)))
                         (coe d_fret_140 (coe v4)) (coe d_fclosure_142 (coe v4))
                         (coe d_flink_144 (coe v4)))
             else coe
                    (\ v3 ->
                       case coe v3 of
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                           -> coe (\ v5 -> d_push'45'word_2320 (coe v0) (coe v4) (coe v5))
                         MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           -> coe (\ v4 -> coe du_flat'45'fault_162 (coe v4))
                         _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe (\ v2 v3 -> coe du_flat'45'fault_162 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-push-at
d_do'45'push'45'at_2348 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> T_FlatState_120 -> T_FlatState_120
d_do'45'push'45'at_2348 v0 v1 v2 v3
  = coe
      d_push'45'if_2332 v0
      (coe
         du_tag'45'test_166
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1230 (coe v0)
            (coe d_floc_134 (coe v3))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 (coe v1)
               (coe v2))))
      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1230
         (coe v0) (coe d_floc_134 (coe v3))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 (coe v1)
            (coe v2)))
      v3
-- Once.CCC.Machine.Flat.FlatMachine.pop-mem
d_pop'45'mem_2358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
d_pop'45'mem_2358 ~v0 v1 v2 = du_pop'45'mem_2358 v1 v2
du_pop'45'mem_2358 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
du_pop'45'mem_2358 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                     (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v3)) v0 v2)
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v3))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v3))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1060 (coe v3))
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v3))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v3))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066 (coe v3))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v2))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v2))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.pop-at
d_pop'45'at_2370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 -> T_FlatState_120
d_pop'45'at_2370 ~v0 v1 = du_pop'45'at_2370 v1
du_pop'45'at_2370 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 -> T_FlatState_120
du_pop'45'at_2370 v0
  = if coe v0
      then coe
             (\ v1 v2 ->
                coe
                  C_mkFlatFull_146
                  (coe
                     du_pop'45'mem_2358 v1
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                        (d_floc_134 (coe v2))
                        (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
                           (coe d_falloc_136 (coe v2)))
                        (0 :: Integer))
                     (d_floc_134 (coe v2)))
                  (coe du_leave'45'frame_1340 (coe d_falloc_136 (coe v2)))
                  (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v2)))
                  (coe d_fret_140 (coe v2)) (coe d_fclosure_142 (coe v2))
                  (coe d_flink_144 (coe v2)))
      else coe (\ v1 v2 -> coe du_flat'45'fault_162 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.do-pop
d_do'45'pop_2380 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 -> T_FlatState_120
d_do'45'pop_2380 ~v0 v1 v2 = du_do'45'pop_2380 v1 v2
du_do'45'pop_2380 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 -> T_FlatState_120
du_do'45'pop_2380 v0 v1
  = coe
      du_pop'45'at_2370
      (eqInt
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
            (coe d_falloc_136 (coe v1)))
         (coe (1 :: Integer)))
      v0 v1
-- Once.CCC.Machine.Flat.FlatMachine.flink-push-if
d_flink'45'push'45'if_2392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'push'45'if_2392 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-pop
d_flink'45'pop_2414 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'pop_2414 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flat-exec-instr
d_flat'45'exec'45'instr_2424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> T_FlatState_120
d_flat'45'exec'45'instr_2424 v0 v1
  = let v2
          = \ v2 v3 ->
              d_flat'45'step'45'straight_1238 (coe v0) (coe v1) (coe v3) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3682
           -> coe (\ v3 v4 -> d_do'45'call_1858 (coe v0) (coe v3) (coe v4))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3690
           -> coe
                (\ v3 v4 ->
                   coe
                     du_save'45'closure'45'at_2282
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1212 (coe v0)
                        (coe d_floc_134 (coe v4))
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                     (coe v4))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3694 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_844
                  -> coe
                       (\ v4 v5 ->
                          d_do'45'nz_1306
                            (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                                  (coe d_floc_134 (coe v5)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v5))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_846
                  -> coe
                       (\ v4 v5 ->
                          d_flat'45'step'45'straight_1238 (coe v0) (coe v1) (coe v5))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'dead_848 v4
                  -> coe
                       (\ v5 v6 ->
                          d_flat'45'step'45'straight_1238 (coe v0) (coe v1) (coe v6))
                _ -> coe v2
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3696 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3590 v4
                  -> coe
                       (\ v5 v6 ->
                          coe
                            C_mkFlatFull_146 (coe d_floc_134 (coe v6))
                            (coe d_falloc_136 (coe v6))
                            (coe addInt (coe (1 :: Integer)) (coe d_fpc_138 (coe v6)))
                            (coe d_fret_140 (coe v6)) (coe d_fclosure_142 (coe v6))
                            (coe d_flink_144 (coe v6)))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3592 v4
                  -> coe
                       (\ v5 v6 ->
                          coe
                            du_do'45'jump_998 (d_find'45'label_222 (coe v0) (coe v5) (coe v4))
                            v6)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3594 v4
                  -> coe
                       (\ v5 v6 ->
                          d_do'45'branch'45'test_1030
                            (coe v0)
                            (coe
                               du_tag'45'test_166
                               (coe
                                  d_flat'45'read'45'tag_176 (coe v0) (coe d_falloc_136 (coe v6))
                                  (coe d_floc_134 (coe v6))))
                            (coe v4) (coe v5) (coe v6))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3596 v4 v5 v6
                  -> coe
                       (\ v7 v8 ->
                          d_do'45'branch'45'test_1030
                            (coe v0)
                            (coe
                               du_polar_1024 (coe v5)
                               (coe
                                  d_reg'45'test_1106 (coe v0) (coe d_falloc_136 (coe v8))
                                  (coe d_floc_134 (coe v8)) (coe v4)))
                            (coe v6) (coe v7) (coe v8))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3598 v4 v5
                  -> coe (\ v6 v7 -> d_do'45'thunk_1792 (coe v0) (coe v5) (coe v7))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3600 v4
                  -> coe
                       (\ v5 v6 ->
                          coe du_do'45'ret_1518 (coe v4) (coe d_fret_140 (coe v6)) (coe v6))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3602 v4
                  -> coe
                       (\ v5 v6 ->
                          coe
                            d_do'45'call'45'at_1802 v0
                            (d_find'45'fn_300 (coe v0) (coe v5) (coe v4)) v6)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3604 v4 v5
                  -> coe (\ v6 v7 -> d_do'45'thunk_1792 (coe v0) (coe v4) (coe v7))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3606
                  -> coe
                       (\ v4 v5 ->
                          coe
                            C_mkFlatFull_146
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                                  (coe d_floc_134 (coe v5)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                                  (coe d_floc_134 (coe v5)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                                  (coe d_floc_134 (coe v5)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                                  (coe d_floc_134 (coe v5)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066
                                  (coe d_floc_134 (coe v5)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                                  (coe d_floc_134 (coe v5))))
                            (coe d_falloc_136 (coe v5)) (coe d_fpc_138 (coe v5))
                            (coe d_fret_140 (coe v5)) (coe d_fclosure_142 (coe v5))
                            (coe d_flink_144 (coe v5)))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3608 v4
                  -> coe (\ v5 v6 -> d_do'45'push_2326 (coe v0) (coe v4) (coe v6))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3610 v4
                  -> coe (\ v5 v6 -> coe du_do'45'pop_2380 (coe v4) (coe v6))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3612 v4 v5
                  -> coe
                       (\ v6 v7 ->
                          d_do'45'push'45'at_2348 (coe v0) (coe v4) (coe v5) (coe v7))
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.Shifted
d_Shifted_2504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_120 -> T_FlatState_120 -> ()
d_Shifted_2504 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ProgFree
d_ProgFree_2516 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 -> ()
d_ProgFree_2516 = erased
-- Once.CCC.Machine.Flat.FlatMachine.shifted-straight
d_shifted'45'straight_2526 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'straight_2526 v0 ~v1 v2 ~v3 v4 v5
  = du_shifted'45'straight_2526 v0 v2 v4 v5
du_shifted'45'straight_2526 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'straight_2526 v0 v1 v2 v3
  = coe
      du_at_2544
      (coe
         d_gate'45'ok_1214 (coe v0) (coe v1) (coe d_floc_134 (coe v2))
         (coe d_falloc_136 (coe v2)))
      (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine._.at
d_at_2544 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_2544 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_at_2544 v6 v7
du_at_2544 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_2544 v0 v1
  = if coe v0
      then case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                      -> case coe v5 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                             -> case coe v7 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                                    -> coe
                                         seq (coe v9)
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                                  (coe v7))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      else (case coe v1 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
                -> case coe v3 of
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                       -> case coe v5 of
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                              -> case coe v7 of
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                                     -> coe
                                          seq (coe v9)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                             (coe v3))
                                   _ -> MAlonzo.RTE.mazUnreachableError
                            _ -> MAlonzo.RTE.mazUnreachableError
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.Flat.FlatMachine.shifted-label
d_shifted'45'label_2588 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'label_2588 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'label_2588 v4
du_shifted'45'label_2588 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'label_2588 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> coe
                                  seq (coe v8)
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                           (coe v6))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-leave
d_shifted'45'leave_2614 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'leave_2614 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'leave_2614 v4
du_shifted'45'leave_2614 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'leave_2614 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> coe
                                  seq (coe v8)
                                  (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v2))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-thunk
d_shifted'45'thunk_2644 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'thunk_2644 ~v0 ~v1 ~v2 ~v3 ~v4 v5
  = du_shifted'45'thunk_2644 v5
du_shifted'45'thunk_2644 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'thunk_2644 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> case coe v8 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                                    -> coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                  (coe v7)
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                     erased (coe v10)))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-ret-aux
d_shifted'45'ret'45'aux_2684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'ret'45'aux_2684 ~v0 ~v1 v2 ~v3 v4 v5 ~v6 v7 ~v8
  = du_shifted'45'ret'45'aux_2684 v2 v4 v5 v7
du_shifted'45'ret'45'aux_2684 ::
  Integer ->
  [Integer] ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'ret'45'aux_2684 v0 v1 v2 v3
  = case coe v1 of
      []
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> case coe v7 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                             -> case coe v9 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                                    -> coe
                                         seq (coe v11)
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                            (coe v5))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v4 v5
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                             -> case coe v11 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
                                    -> coe
                                         seq (coe v13)
                                         (coe
                                            du_to_2744 erased erased erased erased erased erased
                                            (coe
                                               eqInt (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                                                  (coe d_falloc_136 (coe v2)))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.to
d_to_2744 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_to_2744 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12 v13 ~v14
          ~v15
  = du_to_2744 v7 v8 v9 v10 v11 v12 v13
du_to_2744 ::
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_to_2744 v0 v1 v2 v3 v4 v5 v6
  = if coe v6
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5)))))
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5)))))
-- Once.CCC.Machine.Flat.FlatMachine.shifted-ret
d_shifted'45'ret_2758 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'ret_2758 ~v0 ~v1 v2 v3 v4 v5
  = du_shifted'45'ret_2758 v2 v3 v4 v5
du_shifted'45'ret_2758 ::
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'ret_2758 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                             -> coe
                                  seq (coe v11)
                                  (coe
                                     du_shifted'45'ret'45'aux_2684 (coe v0)
                                     (coe d_fret_140 (coe v2)) (coe v1) (coe v3))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-jump
d_shifted'45'jump_2784 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe Integer ->
  Maybe Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'jump_2784 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 ~v7
  = du_shifted'45'jump_2784 v3 v6
du_shifted'45'jump_2784 ::
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'jump_2784 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> case coe v8 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                                    -> coe
                                         seq (coe v10)
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                                  (coe v8))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                      -> case coe v5 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                             -> case coe v7 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                                    -> coe
                                         seq (coe v9)
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                            (coe v3))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-branch
d_shifted'45'branch_2842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Bool ->
  Bool ->
  Maybe Integer ->
  Maybe Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'branch_2842 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_shifted'45'branch_2842 v2 v5 v8
du_shifted'45'branch_2842 ::
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'branch_2842 v0 v1 v2
  = if coe v0
      then coe du_shifted'45'jump_2784 (coe v1) (coe v2)
      else coe du_shifted'45'label_2588 (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.shifted-frame
d_shifted'45'frame_2880 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416) ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'frame_2880 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6
  = du_shifted'45'frame_2880 v6
du_shifted'45'frame_2880 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'frame_2880 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> coe
                                  seq (coe v8)
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                           (coe v6))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-save-closure
d_shifted'45'save'45'closure_2918 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'save'45'closure_2918 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'save'45'closure_2918 v4
du_shifted'45'save'45'closure_2918 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'save'45'closure_2918 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> case coe v8 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                                    -> coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                  (coe v7)
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                     (coe v9) erased))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-halt
d_shifted'45'halt_2946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'halt_2946 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'halt_2946 v4
du_shifted'45'halt_2946 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'halt_2946 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> coe
                                  seq (coe v8)
                                  (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v2))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-fault
d_shifted'45'fault_2974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'fault_2974 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'fault_2974 v4
du_shifted'45'fault_2974 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'fault_2974 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> coe
                                  seq (coe v8)
                                  (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v2))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-push-word
d_shifted'45'push'45'word_3006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'push'45'word_3006 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7
  = du_shifted'45'push'45'word_3006 v6
du_shifted'45'push'45'word_3006 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'push'45'word_3006 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> coe
                                  seq (coe v8)
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                           (coe v6))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-push
d_shifted'45'push_3040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'push_3040 ~v0 ~v1 ~v2 ~v3 ~v4 v5
  = du_shifted'45'push_3040 v5
du_shifted'45'push_3040 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'push_3040 v0
  = coe seq (coe v0) (coe du_shifted'45'push'45'word_3006 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.shifted-push-if
d_shifted'45'push'45'if_3068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'push'45'if_3068 ~v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 ~v8
  = du_shifted'45'push'45'if_3068 v2 v3 v7
du_shifted'45'push'45'if_3068 ::
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'push'45'if_3068 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> if coe v3
             then coe du_shifted'45'label_2588 (coe v2)
             else (case coe v1 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                       -> coe du_shifted'45'push'45'word_3006 (coe v2)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe du_shifted'45'fault_2974 (coe v2)
                     _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_shifted'45'fault_2974 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-push-at
d_shifted'45'push'45'at_3118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'push'45'at_3118 v0 ~v1 v2 v3 v4 v5 v6
  = du_shifted'45'push'45'at_3118 v0 v2 v3 v4 v5 v6
du_shifted'45'push'45'at_3118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'push'45'at_3118 v0 v1 v2 v3 v4 v5
  = coe
      seq (coe v5)
      (coe
         du_shifted'45'push'45'if_3068
         (coe
            du_tag'45'test_166
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1230 (coe v0)
               (coe d_floc_134 (coe v4))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 (coe v1)
                  (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1230 (coe v0)
            (coe d_floc_134 (coe v3))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 (coe v1)
               (coe v2)))
         (coe v5))
-- Once.CCC.Machine.Flat.FlatMachine.shifted-pop-at
d_shifted'45'pop'45'at_3152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'pop'45'at_3152 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8
  = du_shifted'45'pop'45'at_3152 v2 v7
du_shifted'45'pop'45'at_3152 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'pop'45'at_3152 v0 v1
  = if coe v0
      then case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                      -> case coe v5 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                             -> case coe v7 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                                    -> coe
                                         seq (coe v9)
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                                  (coe v7))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe du_shifted'45'fault_2974 (coe v1)
-- Once.CCC.Machine.Flat.FlatMachine.shifted-pop
d_shifted'45'pop_3196 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'pop_3196 ~v0 ~v1 ~v2 v3 ~v4 v5
  = du_shifted'45'pop_3196 v3 v5
du_shifted'45'pop_3196 ::
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'pop_3196 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             seq (coe v3)
             (coe
                du_shifted'45'pop'45'at_3152
                (coe
                   eqInt
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                      (coe d_falloc_136 (coe v0)))
                   (coe (1 :: Integer)))
                (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-call-at
d_shifted'45'call'45'at_3224 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe Integer ->
  Maybe Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'call'45'at_3224 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 ~v7
  = du_shifted'45'call'45'at_3224 v3 v6
du_shifted'45'call'45'at_3224 ::
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'call'45'at_3224 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                             -> case coe v8 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                                    -> case coe v10 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                   erased
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      erased
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                         erased
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                            erased (coe v12)))))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_shifted'45'fault_2974 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-call-code
d_shifted'45'call'45'code_3272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'call'45'code_3272 v0 ~v1 v2 ~v3 v4 ~v5 ~v6 ~v7 v8
  = du_shifted'45'call'45'code_3272 v0 v2 v4 v8
du_shifted'45'call'45'code_3272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'call'45'code_3272 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v5
               -> coe du_shifted'45'fault_2974 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v5
               -> coe du_shifted'45'fault_2974 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v5 v6 v7
               -> coe du_shifted'45'fault_2974 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v5
               -> coe
                    du_shifted'45'call'45'at_3224
                    (coe d_find'45'thunk_294 (coe v0) (coe v2) (coe v5)) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_shifted'45'fault_2974 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-call-sv
d_shifted'45'call'45'sv_3354 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'call'45'sv_3354 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 v8
  = du_shifted'45'call'45'sv_3354 v0 v2 v4 v5 v8
du_shifted'45'call'45'sv_3354 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'call'45'sv_3354 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v5
        -> case coe v5 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
               -> coe du_shifted'45'fault_2974 (coe v4)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
               -> coe
                    seq (coe v4)
                    (coe
                       du_shifted'45'call'45'code_3272 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                          (d_floc_134 (coe v3))
                          (MAlonzo.Code.Once.Memory.HeapAddress.d_sucHL_84 (coe v6)))
                       (coe v2) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v5
        -> coe du_shifted'45'fault_2974 (coe v4)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v5 v6 v7
        -> coe du_shifted'45'fault_2974 (coe v4)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v5
        -> coe du_shifted'45'fault_2974 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-call-closure
d_shifted'45'call'45'closure_3440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'call'45'closure_3440 v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7
  = du_shifted'45'call'45'closure_3440 v0 v3 v4 v7
du_shifted'45'call'45'closure_3440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'call'45'closure_3440 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                             -> coe
                                  seq (coe v11)
                                  (coe
                                     du_shifted'45'call'45'sv_3354 (coe v0)
                                     (coe d_fclosure_142 (coe v2)) (coe v1) (coe v2) (coe v3))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-test
d_shifted'45'test_3478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Maybe Bool ->
  Maybe Bool ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'test_3478 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11
  = du_shifted'45'test_3478 v0 v2 v4 v5 v9
du_shifted'45'test_3478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Maybe Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'test_3478 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_shifted'45'branch_2842 (coe v5)
             (coe d_find'45'label_222 (coe v0) (coe v2) (coe v1)) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_shifted'45'fault_2974 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-nz
d_shifted'45'nz_3522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'nz_3522 v0 ~v1 v2 ~v3 v4 v5
  = du_shifted'45'nz_3522 v0 v2 v4 v5
du_shifted'45'nz_3522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'nz_3522 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v4
        -> coe
             du_shifted'45'fault_2974 (coe du_shifted'45'label_2588 (coe v3))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v4
        -> coe
             du_shifted'45'fault_2974 (coe du_shifted'45'label_2588 (coe v3))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
        -> case coe v5 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    du_shifted'45'straight_2526 (coe v0)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3694
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_844))
                    (coe v2) (coe v3)
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe
                    du_shifted'45'fault_2974 (coe du_shifted'45'label_2588 (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v4
        -> coe
             du_shifted'45'fault_2974 (coe du_shifted'45'label_2588 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-save-at
d_shifted'45'save'45'at_3572 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Bool ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'save'45'at_3572 ~v0 ~v1 v2 ~v3 ~v4 v5
  = du_shifted'45'save'45'at_3572 v2 v5
du_shifted'45'save'45'at_3572 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'save'45'at_3572 v0 v1
  = if coe v0
      then coe du_shifted'45'save'45'closure_2918 (coe v1)
      else coe
             du_shifted'45'fault_2974 (coe du_shifted'45'label_2588 (coe v1))
-- Once.CCC.Machine.Flat.FlatMachine.shifted-instr
d_shifted'45'instr_3610 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'instr_3610 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 v9
  = du_shifted'45'instr_3610 v0 v2 v4 v5 v6 v9
du_shifted'45'instr_3610 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'instr_3610 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678 v6 v7
        -> coe
             du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3680 v6 v7
        -> coe
             du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3682
        -> coe
             du_shifted'45'call'45'closure_3440 (coe v0) (coe v2) (coe v3)
             (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3688 v6 v7 v8
        -> coe
             du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3690
        -> coe
             seq (coe v5)
             (coe
                du_shifted'45'save'45'at_3572
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1212 (coe v0)
                   (coe d_floc_134 (coe v4))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe v5))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3692 v6 v7
        -> coe
             du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3694 v6
        -> case coe v6 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_844
               -> coe
                    seq (coe v5)
                    (coe
                       du_shifted'45'nz_3522 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                             (coe d_floc_134 (coe v4)))
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                       (coe v4) (coe v5))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_846
               -> coe
                    du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'dead_848 v7
               -> coe
                    du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_854 v7 v8 v9 v10 v11
               -> coe
                    du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3696 v6
        -> case coe v6 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3590 v7
               -> coe du_shifted'45'label_2588 (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3592 v7
               -> coe
                    du_shifted'45'jump_2784
                    (coe d_find'45'label_222 (coe v0) (coe v2) (coe v7)) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3594 v7
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> coe
                           seq (coe v9)
                           (coe
                              du_shifted'45'test_3478 (coe v0) (coe v7) (coe v2)
                              (coe
                                 du_tag'45'test_166
                                 (coe
                                    d_flat'45'read'45'tag_176 (coe v0) (coe d_falloc_136 (coe v3))
                                    (coe d_floc_134 (coe v3))))
                              (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3596 v7 v8 v9
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           seq (coe v11)
                           (coe
                              du_shifted'45'test_3478 (coe v0) (coe v9) (coe v2)
                              (coe
                                 du_polar_1024 (coe v8)
                                 (coe
                                    d_reg'45'test_1106 (coe v0) (coe d_falloc_136 (coe v3))
                                    (coe d_floc_134 (coe v3)) (coe v7)))
                              (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3598 v7 v8
               -> coe du_shifted'45'thunk_2644 (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3600 v7
               -> coe du_shifted'45'ret_2758 (coe v7) (coe v3) (coe v4) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3602 v7
               -> coe
                    du_shifted'45'call'45'at_3224
                    (coe d_find'45'fn_300 (coe v0) (coe v2) (coe v7)) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3604 v7 v8
               -> coe du_shifted'45'thunk_2644 (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3606
               -> coe du_shifted'45'leave_2614 (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3608 v7
               -> coe du_shifted'45'push_3040 (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3610 v7
               -> coe du_shifted'45'pop_3196 (coe v3) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3612 v7 v8
               -> coe
                    du_shifted'45'push'45'at_3118 (coe v0) (coe v7) (coe v8) (coe v3)
                    (coe v4) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3698 v6
        -> coe
             du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3700 v6
        -> coe
             du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3702 v6
        -> coe
             du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3704 v6
        -> coe
             du_shifted'45'straight_2526 (coe v0) (coe v1) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.flat-exec-instr-prog-irrelevant
d_flat'45'exec'45'instr'45'prog'45'irrelevant_4030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'prog'45'irrelevant_4030 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-call-code-agree
d_do'45'call'45'code'45'agree_4200 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'code'45'agree_4200 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-call-sv-agree
d_do'45'call'45'sv'45'agree_4248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'sv'45'agree_4248 = erased
-- Once.CCC.Machine.Flat.FlatMachine.test-agree
d_test'45'agree_4294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_test'45'agree_4294 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flat-exec-instr-agree
d_flat'45'exec'45'instr'45'agree_4332 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'agree_4332 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flat-exec-instr-prefix
d_flat'45'exec'45'instr'45'prefix_4532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'prefix_4532 = erased
-- Once.CCC.Machine.Flat.FlatMachine.shift
d_shift_4540 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_120 -> T_FlatState_120
d_shift_4540 ~v0 v1 v2 = du_shift_4540 v1 v2
du_shift_4540 :: Integer -> T_FlatState_120 -> T_FlatState_120
du_shift_4540 v0 v1
  = coe
      C_mkFlatFull_146 (coe d_floc_134 (coe v1))
      (coe d_falloc_136 (coe v1))
      (coe addInt (coe d_fpc_138 (coe v1)) (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22 (coe addInt (coe v0))
         (coe d_fret_140 (coe v1)))
      (coe d_fclosure_142 (coe v1))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_map_64 (addInt (coe v0))
         (d_flink_144 (coe v1)))
-- Once.CCC.Machine.Flat.FlatMachine.shifted-shift
d_shifted'45'shift_4554 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'shift_4554 ~v0 ~v1 ~v2 = du_shifted'45'shift_4554
du_shifted'45'shift_4554 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'shift_4554
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
               (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))))
-- Once.CCC.Machine.Flat.FlatMachine.shifted-eq
d_shifted'45'eq_4566 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shifted'45'eq_4566 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-jump
d_flink'45'do'45'jump_4574 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'jump_4574 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-branch
d_flink'45'do'45'branch_4588 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'branch_4588 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-branch-test
d_flink'45'do'45'branch'45'test_4610 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'branch'45'test_4610 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-nz
d_flink'45'do'45'nz_4630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'nz_4630 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-ret
d_flink'45'do'45'ret_4648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'ret_4648 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.to
d_to_4668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  T_FlatState_120 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_to_4668 = erased
-- Once.CCC.Machine.Flat.FlatMachine.FlinkView
d_FlinkView_4672 a0 a1 = ()
data T_FlinkView_4672
  = C_fv'45'call_4676 |
    C_fv'45'call'45'fn_4680 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 |
    C_fv'45'thunk_4686 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
                       Integer |
    C_fv'45'start_4692 Integer Integer | C_fv'45'pres_4698
-- Once.CCC.Machine.Flat.FlatMachine.flinkView
d_flinkView_4702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlinkView_4672
d_flinkView_4702 ~v0 v1 = du_flinkView_4702 v1
du_flinkView_4702 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_FlinkView_4672
du_flinkView_4702 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678 v1 v2
        -> coe C_fv'45'pres_4698
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3680 v1 v2
        -> coe C_fv'45'pres_4698
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3682
        -> coe C_fv'45'call_4676
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3688 v1 v2 v3
        -> coe C_fv'45'pres_4698
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3690
        -> coe C_fv'45'pres_4698
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3692 v1 v2
        -> coe C_fv'45'pres_4698
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3694 v1
        -> coe seq (coe v1) (coe C_fv'45'pres_4698)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3696 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3590 v2
               -> coe C_fv'45'pres_4698
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3592 v2
               -> coe C_fv'45'pres_4698
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3594 v2
               -> coe C_fv'45'pres_4698
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3596 v2 v3 v4
               -> coe C_fv'45'pres_4698
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3598 v2 v3
               -> coe C_fv'45'thunk_4686 v2 v3
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3600 v2
               -> coe C_fv'45'pres_4698
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3602 v2
               -> coe C_fv'45'call'45'fn_4680 v2
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3604 v2 v3
               -> coe C_fv'45'start_4692 v2 v3
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3606
               -> coe C_fv'45'pres_4698
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3608 v2
               -> coe C_fv'45'pres_4698
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3610 v2
               -> coe C_fv'45'pres_4698
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3612 v2 v3
               -> coe C_fv'45'pres_4698
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3698 v1
        -> coe C_fv'45'pres_4698
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3700 v1
        -> coe C_fv'45'pres_4698
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3702 v1
        -> coe C_fv'45'pres_4698
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3704 v1
        -> coe C_fv'45'pres_4698
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.slot-straight
d_slot'45'straight_4858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'straight_4858 = erased
-- Once.CCC.Machine.Flat.FlatMachine.slot-gate-ok
d_slot'45'gate'45'ok_4916 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'gate'45'ok_4916 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6
  = du_slot'45'gate'45'ok_4916 v4
du_slot'45'gate'45'ok_4916 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'gate'45'ok_4916 v0 = coe du_slot'45'in_2192 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine.slot-go
d_slot'45'go_4938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'go_4938 = erased
-- Once.CCC.Machine.Flat.FlatMachine.slot-go-ok
d_slot'45'go'45'ok_4958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'go'45'ok_4958 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.nf′
d_nf'8242'_4974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nf'8242'_4974 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat
d_exec'45'flat_4980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> T_FlatState_120
d_exec'45'flat_4980 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_step'45'dispatch_4982 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1060
                   (coe d_floc_134 (coe v3)))
                (coe v4) (coe v2) (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine.step-dispatch
d_step'45'dispatch_4982 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> T_FlatState_120
d_step'45'dispatch_4982 v0 v1 v2 v3 v4
  = if coe v1
      then coe v4
      else coe
             d_fetch'45'dispatch_4984 v0
             (coe du_fetch_306 (coe v3) (coe d_fpc_138 (coe v4))) v2 v3 v4
-- Once.CCC.Machine.Flat.FlatMachine.fetch-dispatch
d_fetch'45'dispatch_4984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> T_FlatState_120
d_fetch'45'dispatch_4984 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 v5 ->
                d_exec'45'flat_4980
                  (coe v0) (coe v3) (coe v4)
                  (coe d_flat'45'exec'45'instr_2424 v0 v2 v4 v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 v3 v4 ->
                coe
                  C_mkFlatFull_146
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                        (coe d_floc_134 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                        (coe d_floc_134 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                        (coe d_floc_134 (coe v4)))
                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                        (coe d_floc_134 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                        (coe d_floc_134 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066
                        (coe d_floc_134 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                        (coe d_floc_134 (coe v4))))
                  (coe d_falloc_136 (coe v4)) (coe d_fpc_138 (coe v4))
                  (coe d_fret_140 (coe v4)) (coe d_fclosure_142 (coe v4))
                  (coe d_flink_144 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-reloc
d_exec'45'flat'45'reloc_5030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'flat'45'reloc_5030 v0 v1 v2 v3 v4 v5 ~v6 ~v7 v8
  = du_exec'45'flat'45'reloc_5030 v0 v1 v2 v3 v4 v5 v8
du_exec'45'flat'45'reloc_5030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'flat'45'reloc_5030 v0 v1 v2 v3 v4 v5 v6
  = case coe v1 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                seq (coe v6)
                (coe
                   du_reloc'45'step_5052 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1060
                      (coe d_floc_134 (coe v4)))
                   (coe v7) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)))
-- Once.CCC.Machine.Flat.FlatMachine.reloc-step
d_reloc'45'step_5052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_reloc'45'step_5052 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8 v9
  = du_reloc'45'step_5052 v0 v1 v2 v3 v4 v5 v6 v9
du_reloc'45'step_5052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_reloc'45'step_5052 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v1
      then coe v7
      else (case coe v7 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                -> case coe v9 of
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                       -> coe
                            seq (coe v11)
                            (coe
                               du_reloc'45'fetch_5074 (coe v0)
                               (coe
                                  du_fetch_306
                                  (coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v4))
                                  (coe d_fpc_138 (coe v5)))
                               (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7))
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.Flat.FlatMachine.reloc-fetch
d_reloc'45'fetch_5074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_reloc'45'fetch_5074 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8 v9
  = du_reloc'45'fetch_5074 v0 v1 v2 v3 v4 v5 v6 v9
du_reloc'45'fetch_5074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_reloc'45'fetch_5074 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             du_exec'45'flat'45'reloc_5030 (coe v0) (coe v2) (coe v3) (coe v4)
             (coe
                d_flat'45'exec'45'instr_2424 v0 v8
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v4))
                v5)
             (coe d_flat'45'exec'45'instr_2424 v0 v8 v4 v6)
             (coe
                du_shifted'45'instr_3610 (coe v0) (coe v8) (coe v4) (coe v5)
                (coe v6) (coe v7))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_shifted'45'halt_2946 (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-halted
d_exec'45'flat'45'halted_5174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'halted_5174 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-step
d_exec'45'flat'45'step_5198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'step_5198 = erased
-- Once.CCC.Machine.Flat.FlatMachine.≡ᵇ-true
d_'8801''7495''45'true_5224 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'true_5224 = erased
-- Once.CCC.Machine.Flat.FlatMachine.lab-eq
d_lab'45'eq_5236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lab'45'eq_5236 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.just-inj
d_just'45'inj_5252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_5252 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-go-lands
d_fl'45'go'45'lands_5266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fl'45'go'45'lands_5266 v0 v1 v2 v3 v4 ~v5
  = du_fl'45'go'45'lands_5266 v0 v1 v2 v3 v4
du_fl'45'go'45'lands_5266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fl'45'go'45'lands_5266 v0 v1 v2 v3 v4
  = case coe v1 of
      (:) v5 v6
        -> coe
             du_go_5318 (coe v0) (coe v6) (coe v2) (coe v3) (coe v4)
             (coe du_label'45'of'63'_182 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.step
d_step_5294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_5294 v0 ~v1 v2 v3 v4 ~v5 ~v6 v7 ~v8
  = du_step_5294 v0 v2 v3 v4 v7
du_step_5294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_step_5294 v0 v1 v2 v3 v4
  = let v5
          = coe
              du_fl'45'go'45'lands_5266 (coe v0) (coe v1) (coe v2)
              (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4) in
    coe
      (case coe v5 of
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
           -> case coe v7 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe addInt (coe (1 :: Integer)) (coe v6))
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v9))
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_5318 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_5318 v0 ~v1 v2 v3 v4 v5 ~v6 v7 ~v8 ~v9
  = du_go_5318 v0 v2 v3 v4 v5 v7
du_go_5318 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_5318 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_match_5342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v6)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_step_5294 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._._.match
d_match_5342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_match_5342 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 v10 ~v11 ~v12
  = du_match_5342 v0 v4 v5 v6 v7 v10
du_match_5342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_match_5342 v0 v1 v2 v3 v4 v5
  = if coe v5
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
      else coe du_step_5294 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.CCC.Machine.Flat.FlatMachine._._._.just-inj
d_just'45'inj_5356 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_5356 = erased
-- Once.CCC.Machine.Flat.FlatMachine.find-label-lands
d_find'45'label'45'lands_5382 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'label'45'lands_5382 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-offend
d_exec'45'flat'45'offend_5420 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'offend_5420 = erased
-- Once.CCC.Machine.Flat.FlatMachine.StraightStep
d_StraightStep_5440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 -> ()
d_StraightStep_5440 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-straight-step
d_exec'45'flat'45'straight'45'step_5456 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  ([MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
   T_FlatState_120 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'straight'45'step_5456 = erased
-- Once.CCC.Machine.Flat.FlatMachine.Straight
d_Straight_5472 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] -> ()
d_Straight_5472 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fetch-All
d_fetch'45'All_5482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
   ()) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_fetch'45'All_5482 ~v0 ~v1 v2 v3 ~v4 v5 ~v6
  = du_fetch'45'All_5482 v2 v3 v5
du_fetch'45'All_5482 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> AgdaAny
du_fetch'45'All_5482 v0 v1 v2
  = case coe v0 of
      (:) v3 v4
        -> case coe v1 of
             0 -> case coe v2 of
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7 v8
                      -> coe v7
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe
                    (case coe v2 of
                       MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v8 v9
                         -> coe du_fetch'45'All_5482 (coe v4) (coe v5) (coe v9)
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fetch-Straight
d_fetch'45'Straight_5506 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45'Straight_5506 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-invariant
d_exec'45'flat'45'invariant_5528 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (T_FlatState_120 -> AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
   ()) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
   T_FlatState_120 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (T_FlatState_120 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  T_FlatState_120 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'invariant_5528 = erased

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
import qualified MAlonzo.Code.Once.Type

-- Once.CCC.Machine.Flat.FlatMachine._.load-ok?
d_load'45'ok'63'_76 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3510 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 -> Bool
d_load'45'ok'63'_76 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'ok'63'_6508 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine._.load-src
d_load'45'src_78 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3510 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948
d_load'45'src_78 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'src_6548 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine._.store-ok?
d_store'45'ok'63'_82 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3502 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 -> Bool
d_store'45'ok'63'_82 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'ok'63'_6530
      (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine._.store-place
d_store'45'place_84 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3502 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948
d_store'45'place_84 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'place_6628 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine.FlatState
d_FlatState_86 a0 = ()
data T_FlatState_86
  = C_mkFlatFull_112 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948
                     MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 Integer
                     [Integer] MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
                     (Maybe Integer)
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.floc
d_floc_100 ::
  T_FlatState_86 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948
d_floc_100 v0
  = case coe v0 of
      C_mkFlatFull_112 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.falloc
d_falloc_102 ::
  T_FlatState_86 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282
d_falloc_102 v0
  = case coe v0 of
      C_mkFlatFull_112 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.fpc
d_fpc_104 :: T_FlatState_86 -> Integer
d_fpc_104 v0
  = case coe v0 of
      C_mkFlatFull_112 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.fret
d_fret_106 :: T_FlatState_86 -> [Integer]
d_fret_106 v0
  = case coe v0 of
      C_mkFlatFull_112 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.fclosure
d_fclosure_108 ::
  T_FlatState_86 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_108 v0
  = case coe v0 of
      C_mkFlatFull_112 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.FlatState.flink
d_flink_110 :: T_FlatState_86 -> Maybe Integer
d_flink_110 v0
  = case coe v0 of
      C_mkFlatFull_112 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.mkFlat
d_mkFlat_114 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  Integer -> T_FlatState_86
d_mkFlat_114 v0 v1 v2
  = coe
      C_mkFlatFull_112 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70
         (coe (0 :: Integer)))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.CCC.Machine.Flat.FlatMachine.sv-is-zero
d_sv'45'is'45'zero_122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
d_sv'45'is'45'zero_122 ~v0 v1 = du_sv'45'is'45'zero_122 v1
du_sv'45'is'45'zero_122 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
du_sv'45'is'45'zero_122 v0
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
d_tag'45'zf_124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
d_tag'45'zf_124 ~v0 v1 = du_tag'45'zf_124 v1
du_tag'45'zf_124 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Bool
du_tag'45'zf_124 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe du_sv'45'is'45'zero_122 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.flat-fault
d_flat'45'fault_128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_FlatState_86 -> T_FlatState_86
d_flat'45'fault_128 ~v0 v1 = du_flat'45'fault_128 v1
du_flat'45'fault_128 :: T_FlatState_86 -> T_FlatState_86
du_flat'45'fault_128 v0
  = coe
      C_mkFlatFull_112
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_984
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
            (coe d_floc_100 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_970
            (coe d_floc_100 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
            (coe d_floc_100 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_976
            (coe d_floc_100 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_978
            (coe d_floc_100 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_982
            (coe d_floc_100 (coe v0))))
      (coe d_falloc_102 (coe v0)) (coe d_fpc_104 (coe v0))
      (coe d_fret_106 (coe v0)) (coe d_fclosure_108 (coe v0))
      (coe d_flink_110 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.tag-test
d_tag'45'test_132 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe Bool
d_tag'45'test_132 ~v0 v1 = du_tag'45'test_132 v1
du_tag'45'test_132 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe Bool
du_tag'45'test_132 v0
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
d_flat'45'read'45'at_134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_flat'45'read'45'at_134 ~v0 v1 v2
  = du_flat'45'read'45'at_134 v1 v2
du_flat'45'read'45'at_134 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_flat'45'read'45'at_134 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1496 (coe v0)
             (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.flat-read-tag
d_flat'45'read'45'tag_142 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_flat'45'read'45'tag_142 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1136
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1126 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe
         du_flat'45'read'45'at_134 (coe v2)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'gate_2576 (coe v0)
            (coe v1) (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.du_sv'45'as'45'loc_2244
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                  (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)))))
-- Once.CCC.Machine.Flat.FlatMachine.label-of?
d_label'45'of'63'_148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_label'45'of'63'_148 ~v0 v1 = du_label'45'of'63'_148 v1
du_label'45'of'63'_148 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_label'45'of'63'_148 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3550 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3450 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.Flat.FlatMachine.fl-go
d_fl'45'go_152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'go_152 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v4 v5
        -> coe
             d_fl'45'at_154 (coe v0) (coe du_label'45'of'63'_148 (coe v4))
             (coe v5) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fl-at
d_fl'45'at_154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'at_154 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_fl'45'label'45'match_156 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v5)
                (coe v3))
             (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_fl'45'go_152 (coe v0) (coe v2) (coe v3)
             (coe addInt (coe (1 :: Integer)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fl-label-match
d_fl'45'label'45'match_156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'label'45'match_156 v0 v1 v2 v3 v4
  = if coe v1
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
      else coe
             d_fl'45'go_152 (coe v0) (coe v2) (coe v3)
             (coe addInt (coe (1 :: Integer)) (coe v4))
-- Once.CCC.Machine.Flat.FlatMachine.find-label
d_find'45'label_188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'label_188 v0 v1 v2
  = coe
      d_fl'45'go_152 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
-- Once.CCC.Machine.Flat.FlatMachine.entry-of?
d_entry'45'of'63'_194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_entry'45'of'63'_194 ~v0 v1 = du_entry'45'of'63'_194 v1
du_entry'45'of'63'_194 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_entry'45'of'63'_194 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3550 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3458 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.Flat.FlatMachine.thunk-part
d_thunk'45'part_198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_thunk'45'part_198 ~v0 v1 = du_thunk'45'part_198 v1
du_thunk'45'part_198 ::
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_thunk'45'part_198 v0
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
d_thunk'45'of'63'_202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_thunk'45'of'63'_202 ~v0 v1 = du_thunk'45'of'63'_202 v1
du_thunk'45'of'63'_202 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_thunk'45'of'63'_202 v0
  = coe du_thunk'45'part_198 (coe du_entry'45'of'63'_194 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.entry→thunk
d_entry'8594'thunk_210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry'8594'thunk_210 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-go
d_ft'45'go_218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'go_218 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v4 v5
        -> coe
             d_ft'45'at_220 (coe v0) (coe du_entry'45'of'63'_194 (coe v4))
             (coe v5) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.ft-at
d_ft'45'at_220 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'at_220 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_ft'45'match_222 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7473'__136 (coe v5)
                (coe v3))
             (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_ft'45'go_218 (coe v0) (coe v2) (coe v3)
             (coe addInt (coe (1 :: Integer)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.ft-match
d_ft'45'match_222 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'match_222 v0 v1 v2 v3 v4
  = if coe v1
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
      else coe
             d_ft'45'go_218 (coe v0) (coe v2) (coe v3)
             (coe addInt (coe (1 :: Integer)) (coe v4))
-- Once.CCC.Machine.Flat.FlatMachine.find-entry
d_find'45'entry_254 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe Integer
d_find'45'entry_254 v0 v1 v2
  = coe
      d_ft'45'go_218 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
-- Once.CCC.Machine.Flat.FlatMachine.find-thunk
d_find'45'thunk_260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'thunk_260 v0 v1 v2
  = coe
      d_find'45'entry_254 (coe v0) (coe v1)
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.find-fn
d_find'45'fn_266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Maybe Integer
d_find'45'fn_266 v0 v1 v2
  = coe
      d_find'45'entry_254 (coe v0) (coe v1)
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.fetch
d_fetch_272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530
d_fetch_272 ~v0 v1 v2 = du_fetch_272 v1 v2
du_fetch_272 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530
du_fetch_272 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_fetch_272 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fetch-++-left
d_fetch'45''43''43''45'left_288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45''43''43''45'left_288 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fetch-++-right
d_fetch'45''43''43''45'right_324 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45''43''43''45'right_324 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-go-++-miss
d_fl'45'go'45''43''43''45'miss_346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'go'45''43''43''45'miss_346 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-at-++-miss
d_fl'45'at'45''43''43''45'miss_358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'at'45''43''43''45'miss_358 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-match-++-miss
d_fl'45'match'45''43''43''45'miss_370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'match'45''43''43''45'miss_370 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-go-++-miss
d_ft'45'go'45''43''43''45'miss_438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'go'45''43''43''45'miss_438 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-at-++-miss
d_ft'45'at'45''43''43''45'miss_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'at'45''43''43''45'miss_450 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-match-++-miss
d_ft'45'match'45''43''43''45'miss_462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'match'45''43''43''45'miss_462 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-go-prefix
d_ft'45'go'45'prefix_532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'go'45'prefix_532 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-at-prefix
d_ft'45'at'45'prefix_546 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'at'45'prefix_546 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ft-match-prefix
d_ft'45'match'45'prefix_560 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'match'45'prefix_560 = erased
-- Once.CCC.Machine.Flat.FlatMachine.just-injℕ
d_just'45'injℕ_638 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'injℕ_638 = erased
-- Once.CCC.Machine.Flat.FlatMachine.thunk-of?-sound
d_thunk'45'of'63''45'sound_646 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thunk'45'of'63''45'sound_646 ~v0 v1 ~v2 ~v3
  = du_thunk'45'of'63''45'sound_646 v1
du_thunk'45'of'63''45'sound_646 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_thunk'45'of'63''45'sound_646 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3550 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3458 v2 v3
               -> coe
                    seq (coe v2)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.entry-of?-sound
d_entry'45'of'63''45'sound_660 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entry'45'of'63''45'sound_660 ~v0 v1 ~v2 ~v3
  = du_entry'45'of'63''45'sound_660 v1
du_entry'45'of'63''45'sound_660 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_entry'45'of'63''45'sound_660 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3550 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3458 v2 v3
               -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.ft-go-sound
d_ft'45'go'45'sound_680 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ft'45'go'45'sound_680 v0 v1 v2 v3 v4 ~v5
  = du_ft'45'go'45'sound_680 v0 v1 v2 v3 v4
du_ft'45'go'45'sound_680 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ft'45'go'45'sound_680 v0 v1 v2 v3 v4
  = case coe v1 of
      (:) v5 v6
        -> coe
             du_go_710 (coe v0) (coe v5) (coe v6) (coe v2) (coe v3) (coe v4)
             (coe du_entry'45'of'63'_194 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_710 v0 v1 v2 v3 v4 v5 ~v6 v7 ~v8
  = du_go_710 v0 v1 v2 v3 v4 v5 v7
du_go_710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_710 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_go'45'm_720 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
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
                      du_ft'45'go'45'sound_680 (coe v0) (coe v2) (coe v3)
                      (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_ft'45'go'45'sound_680 (coe v0) (coe v2) (coe v3)
                         (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v5)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go-m
d_go'45'm_720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go'45'm_720 v0 v1 v2 v3 v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_go'45'm_720 v0 v1 v2 v3 v4 v5 v8
du_go'45'm_720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go'45'm_720 v0 v1 v2 v3 v4 v5 v6
  = if coe v6
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe du_ts_732 (coe v1)))
                   erased))
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_ft'45'go'45'sound_680 (coe v0) (coe v2) (coe v3)
                      (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_ft'45'go'45'sound_680 (coe v0) (coe v2) (coe v3)
                         (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v5)))))
-- Once.CCC.Machine.Flat.FlatMachine._._.ts
d_ts_732 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ts_732 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 = du_ts_732 v1
du_ts_732 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ts_732 v0 = coe du_entry'45'of'63''45'sound_660 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine._._.acc≡j
d_acc'8801'j_734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_acc'8801'j_734 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.j≡
d_j'8801'_740 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_j'8801'_740 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.fe
d_fe_742 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_742 = erased
-- Once.CCC.Machine.Flat.FlatMachine.label-of?-sound
d_label'45'of'63''45'sound_772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_label'45'of'63''45'sound_772 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-go-sound
d_fl'45'go'45'sound_788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fl'45'go'45'sound_788 v0 v1 v2 v3 v4 ~v5
  = du_fl'45'go'45'sound_788 v0 v1 v2 v3 v4
du_fl'45'go'45'sound_788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fl'45'go'45'sound_788 v0 v1 v2 v3 v4
  = case coe v1 of
      (:) v5 v6
        -> coe
             du_go_816 (coe v0) (coe v6) (coe v2) (coe v3) (coe v4)
             (coe du_label'45'of'63'_148 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_816 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_816 v0 ~v1 v2 v3 v4 v5 ~v6 v7 ~v8
  = du_go_816 v0 v2 v3 v4 v5 v7
du_go_816 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_816 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_go'45'm_824 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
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
                      du_fl'45'go'45'sound_788 (coe v0) (coe v1) (coe v2)
                      (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_fl'45'go'45'sound_788 (coe v0) (coe v1) (coe v2)
                         (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go-m
d_go'45'm_824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go'45'm_824 v0 ~v1 v2 v3 v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_go'45'm_824 v0 v2 v3 v4 v5 v8
du_go'45'm_824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go'45'm_824 v0 v1 v2 v3 v4 v5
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
                      du_fl'45'go'45'sound_788 (coe v0) (coe v1) (coe v2)
                      (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         du_fl'45'go'45'sound_788 (coe v0) (coe v1) (coe v2)
                         (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v4)))))
-- Once.CCC.Machine.Flat.FlatMachine._._.acc≡j
d_acc'8801'j_836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_acc'8801'j_836 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.j≡
d_j'8801'_842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_j'8801'_842 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.fe
d_fe_844 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_844 = erased
-- Once.CCC.Machine.Flat.FlatMachine.find-label-sound
d_find'45'label'45'sound_876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'label'45'sound_876 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.r
d_r_890 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r_890 v0 v1 v2 v3 ~v4 = du_r_890 v0 v1 v2 v3
du_r_890 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_r_890 v0 v1 v2 v3
  = coe
      du_fl'45'go'45'sound_788 (coe v0) (coe v1) (coe v2)
      (coe (0 :: Integer)) (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine._.d
d_d_892 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_d_892 v0 v1 v2 v3 ~v4 = du_d_892 v0 v1 v2 v3
du_d_892 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Integer
du_d_892 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe du_r_890 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine._.j≡d
d_j'8801'd_894 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_j'8801'd_894 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.fe
d_fe_896 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_896 = erased
-- Once.CCC.Machine.Flat.FlatMachine.find-entry-sound
d_find'45'entry'45'sound_908 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_find'45'entry'45'sound_908 v0 v1 v2 v3 ~v4
  = du_find'45'entry'45'sound_908 v0 v1 v2 v3
du_find'45'entry'45'sound_908 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_find'45'entry'45'sound_908 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_b_928 (coe v0) (coe v1) (coe v2) (coe v3)) erased
-- Once.CCC.Machine.Flat.FlatMachine._.r
d_r_922 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r_922 v0 v1 v2 v3 ~v4 = du_r_922 v0 v1 v2 v3
du_r_922 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_r_922 v0 v1 v2 v3
  = coe
      du_ft'45'go'45'sound_680 (coe v0) (coe v1) (coe v2)
      (coe (0 :: Integer)) (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine._.d
d_d_924 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_d_924 v0 v1 v2 v3 ~v4 = du_d_924 v0 v1 v2 v3
du_d_924 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer -> Integer
du_d_924 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe du_r_922 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine._.j≡d
d_j'8801'd_926 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_j'8801'd_926 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.b
d_b_928 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_b_928 v0 v1 v2 v3 ~v4 = du_b_928 v0 v1 v2 v3
du_b_928 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer -> Integer
du_b_928 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_r_922 (coe v0) (coe v1) (coe v2) (coe v3))))
-- Once.CCC.Machine.Flat.FlatMachine._.fe
d_fe_930 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_930 = erased
-- Once.CCC.Machine.Flat.FlatMachine.find-thunk-sound
d_find'45'thunk'45'sound_942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_find'45'thunk'45'sound_942 v0 v1 v2 v3 v4
  = coe
      du_find'45'entry'45'sound_908 (coe v0) (coe v1)
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2)) v3
-- Once.CCC.Machine.Flat.FlatMachine.do-jump
d_do'45'jump_948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> T_FlatState_86 -> T_FlatState_86
d_do'45'jump_948 ~v0 v1 = du_do'45'jump_948 v1
du_do'45'jump_948 ::
  Maybe Integer -> T_FlatState_86 -> T_FlatState_86
du_do'45'jump_948 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             (\ v2 ->
                coe
                  C_mkFlatFull_112 (coe d_floc_100 (coe v2))
                  (coe d_falloc_102 (coe v2)) (coe v1) (coe d_fret_106 (coe v2))
                  (coe d_fclosure_108 (coe v2)) (coe d_flink_110 (coe v2)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v1 ->
                coe
                  C_mkFlatFull_112
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_984
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
                        (coe d_floc_100 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_970
                        (coe d_floc_100 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
                        (coe d_floc_100 (coe v1)))
                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_976
                        (coe d_floc_100 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_978
                        (coe d_floc_100 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_980
                        (coe d_floc_100 (coe v1)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_982
                        (coe d_floc_100 (coe v1))))
                  (coe d_falloc_102 (coe v1)) (coe d_fpc_104 (coe v1))
                  (coe d_fret_106 (coe v1)) (coe d_fclosure_108 (coe v1))
                  (coe d_flink_110 (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-branch-at
d_do'45'branch'45'at_956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Maybe Integer -> T_FlatState_86 -> T_FlatState_86
d_do'45'branch'45'at_956 ~v0 v1 = du_do'45'branch'45'at_956 v1
du_do'45'branch'45'at_956 ::
  Bool -> Maybe Integer -> T_FlatState_86 -> T_FlatState_86
du_do'45'branch'45'at_956 v0
  = if coe v0
      then coe (\ v1 v2 -> coe du_do'45'jump_948 v1 v2)
      else coe
             (\ v1 v2 ->
                coe
                  C_mkFlatFull_112 (coe d_floc_100 (coe v2))
                  (coe d_falloc_102 (coe v2))
                  (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v2)))
                  (coe d_fret_106 (coe v2)) (coe d_fclosure_108 (coe v2))
                  (coe d_flink_110 (coe v2)))
-- Once.CCC.Machine.Flat.FlatMachine.do-branch
d_do'45'branch_964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> T_FlatState_86
d_do'45'branch_964 v0 v1 v2 v3 v4
  = coe
      du_do'45'branch'45'at_956 v1
      (d_find'45'label_188 (coe v0) (coe v3) (coe v2)) v4
-- Once.CCC.Machine.Flat.FlatMachine.polar
d_polar_974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Maybe Bool -> Maybe Bool
d_polar_974 ~v0 v1 v2 = du_polar_974 v1 v2
du_polar_974 :: Bool -> Maybe Bool -> Maybe Bool
du_polar_974 v0 v1
  = if coe v0
      then coe v1
      else (case coe v1 of
              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
                -> coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v2))
              MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.Flat.FlatMachine.reg-test
d_reg'45'test_980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Cond_780 -> Maybe Bool
d_reg'45'test_980 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_782 v3
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1136
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1126 (coe v0) (coe v1)
                (coe v3))
             (coe
                du_tag'45'test_132
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v1))
                      (coe v3))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_784 v3 v4 v5
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.d_cmpTest_1168 (coe v0)
             (coe v3)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1136
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1126 (coe v0) (coe v1)
                   (coe v4))
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v1))
                      (coe v4))))
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWord_1144 (coe v0)
                (coe v1) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-branch-test
d_do'45'branch'45'test_994 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> T_FlatState_86
d_do'45'branch'45'test_994 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_do'45'branch_964 (coe v0) (coe v5) (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_flat'45'fault_128 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.in-frame
d_in'45'frame_1010 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
d_in'45'frame_1010 ~v0 v1 v2 = du_in'45'frame_1010 v1 v2
du_in'45'frame_1010 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
du_in'45'frame_1010 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             ltInt (coe v2)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1412
                (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.slot-ok
d_slot'45'ok_1018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
d_slot'45'ok_1018 ~v0 v1 v2 = du_slot'45'ok_1018 v1 v2
du_slot'45'ok_1018 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
du_slot'45'ok_1018 v0 v1
  = coe
      du_in'45'frame_1010
      (coe
         MAlonzo.Code.Once.CCC.Machine.InstrSlot.d_slot'45'of_18 (coe v0))
      (coe v1)
-- Once.CCC.Machine.Flat.FlatMachine.block-base?
d_block'45'base'63'_1024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
d_block'45'base'63'_1024 ~v0 v1 v2 v3
  = du_block'45'base'63'_1024 v1 v2 v3
du_block'45'base'63'_1024 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
du_block'45'base'63'_1024 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_baseOk_5250 (coe v0)
      (coe v1) (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.present
d_present_1034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> Maybe AgdaAny -> Bool
d_present_1034 ~v0 ~v1 v2 = du_present_1034 v2
du_present_1034 :: Maybe AgdaAny -> Bool
du_present_1034 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.opnds-gated
d_opnds'45'gated_1036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_772] -> Bool
d_opnds'45'gated_1036 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_774 v6
               -> coe d_opnds'45'gated_1036 (coe v0) (coe v1) (coe v2) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_776 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe
                       du_present_1034
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'gate_2576 (coe v0)
                          (coe v1) (coe v7)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.du_sv'45'as'45'loc_2244
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                                (coe v6)))))
                    (coe d_opnds'45'gated_1036 (coe v0) (coe v1) (coe v2) (coe v5))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_778 v6
               -> coe d_opnds'45'gated_1036 (coe v0) (coe v1) (coe v2) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.opnds-fit
d_opnds'45'fit_1068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_772] -> Bool
d_opnds'45'fit_1068 ~v0 v1 v2 = du_opnds'45'fit_1068 v1 v2
du_opnds'45'fit_1068 ::
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_772] -> Bool
du_opnds'45'fit_1068 v0 v1
  = if coe v0
      then coe v0
      else (case coe v1 of
              [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
              (:) v2 v3
                -> case coe v2 of
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_774 v4
                       -> coe du_opnds'45'fit_1068 (coe v0) (coe v3)
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_776 v4 v5 -> coe v0
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_778 v4 -> coe v0
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.Flat.FlatMachine.free-ok
d_free'45'ok_1086 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
d_free'45'ok_1086 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3548 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_788
                  -> coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_nz'45'gate_868 (coe v0)
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_790
                  -> coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_nz'45'gate_868 (coe v0)
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_796 v6 v7 v8 v9 v10
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe d_opnds'45'gated_1036 (coe v0) (coe v3) (coe v2) (coe v9))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             du_present_1034
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.du_decodeM_1208 (coe v6)
                                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v8))
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_opndWords_1194 (coe v0)
                                   (coe v2) (coe v9))))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.d_regIn_1114 (coe v0)
                                (coe v10))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                (coe
                                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rsig_146 v0 v6 v7
                                   v8)
                                (coe
                                   du_opnds'45'fit_1068
                                   (coe
                                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'memop_148
                                      (coe v0))
                                   (coe v9)))))
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3552 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_block'45'base'63'_1024 (coe v5)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                   (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'ok_202
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3556 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_block'45'base'63'_1024 (coe v5)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                   (coe v3))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_block'45'base'63'_1024 (coe v5)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                      (coe v3))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'ok_202
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'ok_202
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968 (coe v2))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))))
         _ -> coe v4)
-- Once.CCC.Machine.Flat.FlatMachine.gate-at
d_gate'45'at_1118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
d_gate'45'at_1118 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             ltInt (coe v5)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1412
                (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe d_free'45'ok_1086 (coe v0) (coe v2) (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.gate-ok
d_gate'45'ok_1134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 -> Bool
d_gate'45'ok_1134 v0 v1 v2 v3
  = coe
      d_gate'45'at_1118 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.InstrSlot.d_slot'45'of_18 (coe v1))
      (coe v1) (coe v2) (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine.straight-go
d_straight'45'go_1142 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> T_FlatState_86
d_straight'45'go_1142 v0 v1 v2
  = coe
      C_mkFlatFull_112
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6656
            (coe v0) (coe v1) (coe d_floc_100 (coe v2))
            (coe d_falloc_102 (coe v2))))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6656
            (coe v0) (coe v1) (coe d_floc_100 (coe v2))
            (coe d_falloc_102 (coe v2))))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v2)))
      (coe d_fret_106 (coe v2)) (coe d_fclosure_108 (coe v2))
      (coe d_flink_110 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.straight-at
d_straight'45'at_1148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> T_FlatState_86
d_straight'45'at_1148 v0 v1 v2 v3
  = if coe v1
      then coe d_straight'45'go_1142 (coe v0) (coe v2) (coe v3)
      else coe du_flat'45'fault_128 (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine.flat-step-straight
d_flat'45'step'45'straight_1158 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> T_FlatState_86
d_flat'45'step'45'straight_1158 v0 v1 v2
  = coe
      d_straight'45'at_1148 (coe v0)
      (coe
         d_gate'45'ok_1134 (coe v0) (coe v1) (coe d_floc_100 (coe v2))
         (coe d_falloc_102 (coe v2)))
      (coe v1) (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.straight-keeps
d_straight'45'keeps_1170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_86 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> AgdaAny -> AgdaAny -> AgdaAny
d_straight'45'keeps_1170 v0 ~v1 v2 v3 v4 v5
  = du_straight'45'keeps_1170 v0 v2 v3 v4 v5
du_straight'45'keeps_1170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> AgdaAny -> AgdaAny -> AgdaAny
du_straight'45'keeps_1170 v0 v1 v2 v3 v4
  = coe
      du_go_1188 (coe v3) (coe v4)
      (coe
         d_gate'45'ok_1134 (coe v0) (coe v1) (coe d_floc_100 (coe v2))
         (coe d_falloc_102 (coe v2)))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_86 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> AgdaAny -> AgdaAny -> Bool -> AgdaAny
d_go_1188 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_go_1188 v4 v5 v6
du_go_1188 :: AgdaAny -> AgdaAny -> Bool -> AgdaAny
du_go_1188 v0 v1 v2 = if coe v2 then coe v0 else coe v1
-- Once.CCC.Machine.Flat.FlatMachine.flink-straight
d_flink'45'straight_1194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'straight_1194 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fret-straight
d_fret'45'straight_1206 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fret'45'straight_1206 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fclosure-straight
d_fclosure'45'straight_1218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fclosure'45'straight_1218 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-nz
d_do'45'nz_1226 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_86 -> T_FlatState_86
d_do'45'nz_1226 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v3
        -> coe
             du_flat'45'fault_128
             (coe
                C_mkFlatFull_112 (coe d_floc_100 (coe v2))
                (coe d_falloc_102 (coe v2))
                (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v2)))
                (coe d_fret_106 (coe v2)) (coe d_fclosure_108 (coe v2))
                (coe d_flink_110 (coe v2)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v3
        -> coe
             du_flat'45'fault_128
             (coe
                C_mkFlatFull_112 (coe d_floc_100 (coe v2))
                (coe d_falloc_102 (coe v2))
                (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v2)))
                (coe d_fret_106 (coe v2)) (coe d_fclosure_108 (coe v2))
                (coe d_flink_110 (coe v2)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v3 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    d_flat'45'step'45'straight_1158 (coe v0)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3548
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_788))
                    (coe v2)
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe
                    du_flat'45'fault_128
                    (coe
                       C_mkFlatFull_112 (coe d_floc_100 (coe v2))
                       (coe d_falloc_102 (coe v2))
                       (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v2)))
                       (coe d_fret_106 (coe v2)) (coe d_fclosure_108 (coe v2))
                       (coe d_flink_110 (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v3
        -> coe
             du_flat'45'fault_128
             (coe
                C_mkFlatFull_112 (coe d_floc_100 (coe v2))
                (coe d_falloc_102 (coe v2))
                (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v2)))
                (coe d_fret_106 (coe v2)) (coe d_fclosure_108 (coe v2))
                (coe d_flink_110 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.enter-frame
d_enter'45'frame_1238 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282
d_enter'45'frame_1238 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1422
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_130 v0
         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1408
            (coe v2))
         v1)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1408
               (coe v2))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1412
               (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1410
            (coe v2)))
      (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1414 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1416
         (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1418 (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1420 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.enter-call
d_enter'45'call_1244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282
d_enter'45'call_1244 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1422
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_130 v0
         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1408
            (coe v1))
         (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1408
               (coe v1))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1412
               (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1410
            (coe v1)))
      (coe (0 :: Integer))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1414 (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1416
         (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1418 (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1420 (coe v1))
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-aux
d_leave'45'frame'45'aux_1248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282
d_leave'45'frame'45'aux_1248 ~v0 v1
  = du_leave'45'frame'45'aux_1248 v1
du_leave'45'frame'45'aux_1248 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282
du_leave'45'frame'45'aux_1248 v0
  = case coe v0 of
      [] -> coe (\ v1 -> v1)
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    (\ v5 ->
                       coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1422 (coe v3)
                         (coe v2) (coe v4)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1414 (coe v5))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1416
                            (coe v5))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1418 (coe v5))
                         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1420 (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame
d_leave'45'frame_1260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282
d_leave'45'frame_1260 ~v0 v1 = du_leave'45'frame_1260 v1
du_leave'45'frame_1260 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282
du_leave'45'frame_1260 v0
  = coe
      du_leave'45'frame'45'aux_1248
      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1410
         (coe v0))
      v0
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-slots-[]
d_leave'45'frame'45'slots'45''91''93'_1266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'slots'45''91''93'_1266 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-slots-∷
d_leave'45'frame'45'slots'45''8759'_1284 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  AgdaAny ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'slots'45''8759'_1284 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-saved-[]
d_leave'45'frame'45'saved'45''91''93'_1302 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'saved'45''91''93'_1302 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1314 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1314 = erased
-- Once.CCC.Machine.Flat.FlatMachine._._.absurd
d_absurd_1330 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  () -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_absurd_1330 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_absurd_1330
du_absurd_1330 :: AgdaAny
du_absurd_1330 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-saved-∷
d_leave'45'frame'45'saved'45''8759'_1340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  AgdaAny ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'saved'45''8759'_1340 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-next-slot
d_leave'45'frame'45'next'45'slot_1358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'next'45'slot_1358 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1368 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1368 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-heap-ref
d_leave'45'frame'45'heap'45'ref_1378 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'heap'45'ref_1378 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1388 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1388 = erased
-- Once.CCC.Machine.Flat.FlatMachine.leave-frame-block-size
d_leave'45'frame'45'block'45'size_1398 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_leave'45'frame'45'block'45'size_1398 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1408 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1408 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flat-step-frame
d_flat'45'step'45'frame_1416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282) ->
  T_FlatState_86 -> T_FlatState_86
d_flat'45'step'45'frame_1416 v0 v1 v2 v3
  = coe
      C_mkFlatFull_112
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6656
            (coe v0) (coe v1) (coe d_floc_100 (coe v3))
            (coe d_falloc_102 (coe v3))))
      (coe
         v2
         (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6656
               (coe v0) (coe v1) (coe d_floc_100 (coe v3))
               (coe d_falloc_102 (coe v3)))))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v3)))
      (coe d_fret_106 (coe v3)) (coe d_fclosure_108 (coe v3))
      (coe d_flink_110 (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine.ret-land
d_ret'45'land_1424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Integer -> [Integer] -> T_FlatState_86 -> T_FlatState_86
d_ret'45'land_1424 ~v0 v1 = du_ret'45'land_1424 v1
du_ret'45'land_1424 ::
  Bool -> Integer -> [Integer] -> T_FlatState_86 -> T_FlatState_86
du_ret'45'land_1424 v0
  = if coe v0
      then coe
             (\ v1 v2 v3 ->
                coe
                  C_mkFlatFull_112 (coe d_floc_100 (coe v3))
                  (coe du_leave'45'frame_1260 (coe d_falloc_102 (coe v3))) (coe v1)
                  (coe v2) (coe d_fclosure_108 (coe v3)) (coe d_flink_110 (coe v3)))
      else coe (\ v1 v2 v3 -> coe du_flat'45'fault_128 (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine.do-ret
d_do'45'ret_1438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> [Integer] -> T_FlatState_86 -> T_FlatState_86
d_do'45'ret_1438 ~v0 v1 v2 v3 = du_do'45'ret_1438 v1 v2 v3
du_do'45'ret_1438 ::
  Integer -> [Integer] -> T_FlatState_86 -> T_FlatState_86
du_do'45'ret_1438 v0 v1 v2
  = case coe v1 of
      [] -> coe du_flat'45'fault_128 (coe v2)
      (:) v3 v4
        -> coe
             du_ret'45'land_1424
             (eqInt
                (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1412
                   (coe d_falloc_102 (coe v2))))
             v3 v4 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.≡ᵇ-self
d_'8801''7495''45'self_1454 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'self_1454 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ret-pass
d_ret'45'pass_1466 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ret'45'pass_1466 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ret-fault-[]
d_ret'45'fault'45''91''93'_1494 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ret'45'fault'45''91''93'_1494 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-keeps
d_do'45'ret'45'keeps_1518 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_86 -> ()) ->
  Integer ->
  [Integer] ->
  T_FlatState_86 ->
  AgdaAny ->
  (Integer ->
   [Integer] ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny
d_do'45'ret'45'keeps_1518 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_do'45'ret'45'keeps_1518 v2 v3 v4 v5 v6
du_do'45'ret'45'keeps_1518 ::
  Integer ->
  [Integer] ->
  T_FlatState_86 ->
  AgdaAny ->
  (Integer ->
   [Integer] ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny
du_do'45'ret'45'keeps_1518 v0 v1 v2 v3 v4
  = case coe v1 of
      [] -> coe v3
      (:) v5 v6
        -> coe
             du_to_1550 (coe v5) (coe v6) (coe v3) (coe v4)
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1412
                   (coe d_falloc_102 (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.to
d_to_1550 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_86 -> ()) ->
  Integer ->
  Integer ->
  [Integer] ->
  T_FlatState_86 ->
  AgdaAny ->
  (Integer ->
   [Integer] ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_to_1550 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8 ~v9
  = du_to_1550 v3 v4 v6 v7 v8
du_to_1550 ::
  Integer ->
  [Integer] ->
  AgdaAny ->
  (Integer ->
   [Integer] ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Bool -> AgdaAny
du_to_1550 v0 v1 v2 v3 v4
  = if coe v4 then coe v3 v0 v1 erased erased else coe v2
-- Once.CCC.Machine.Flat.FlatMachine.RetPost
d_RetPost_1558 a0 a1 a2 = ()
data T_RetPost_1558
  = C_rp'45'fault_1564 | C_rp'45'ret_1570 Integer [Integer]
-- Once.CCC.Machine.Flat.FlatMachine.retView
d_retView_1576 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_86 -> T_RetPost_1558
d_retView_1576 ~v0 v1 v2 = du_retView_1576 v1 v2
du_retView_1576 :: Integer -> T_FlatState_86 -> T_RetPost_1558
du_retView_1576 v0 v1
  = coe du_go_1588 (coe v0) (coe v1) (coe d_fret_106 (coe v1))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1588 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_RetPost_1558
d_go_1588 ~v0 v1 v2 v3 ~v4 = du_go_1588 v1 v2 v3
du_go_1588 ::
  Integer -> T_FlatState_86 -> [Integer] -> T_RetPost_1558
du_go_1588 v0 v1 v2
  = case coe v2 of
      [] -> coe C_rp'45'fault_1564
      (:) v3 v4
        -> coe
             du_gate_1604 (coe v3) (coe v4)
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1412
                   (coe d_falloc_102 (coe v1))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._._.gate
d_gate_1604 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_RetPost_1558
d_gate_1604 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 ~v7 = du_gate_1604 v3 v4 v6
du_gate_1604 :: Integer -> [Integer] -> Bool -> T_RetPost_1558
du_gate_1604 v0 v1 v2
  = if coe v2
      then coe C_rp'45'ret_1570 v0 v1
      else coe C_rp'45'fault_1564
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-pc-[]
d_do'45'ret'45'pc'45''91''93'_1620 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'pc'45''91''93'_1620 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-pc-∷
d_do'45'ret'45'pc'45''8759'_1636 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'pc'45''8759'_1636 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-fret-[]
d_do'45'ret'45'fret'45''91''93'_1654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'fret'45''91''93'_1654 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-fret-∷
d_do'45'ret'45'fret'45''8759'_1670 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'fret'45''8759'_1670 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-ret-alloc
d_do'45'ret'45'alloc_1692 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'ret'45'alloc_1692 = erased
-- Once.CCC.Machine.Flat.FlatMachine.grow-frame
d_grow'45'frame_1706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282
d_grow'45'frame_1706 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1422
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_130 v0
         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1408
            (coe v2))
         v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1410
         (coe v2))
      (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1414 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1416
         (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1418 (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1420 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine.do-thunk
d_do'45'thunk_1712 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_86 -> T_FlatState_86
d_do'45'thunk_1712 v0 v1 v2
  = coe
      C_mkFlatFull_112
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_984
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
            (coe d_floc_100 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_1552 (coe v0)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_970
               (coe d_floc_100 (coe v2)))
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_130 v0
               (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1408
                  (coe d_falloc_102 (coe v2)))
               v1)
            (coe v1))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
            (coe d_floc_100 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_974
            (coe d_floc_100 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_976
            (coe d_floc_100 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_978
            (coe d_floc_100 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_980
            (coe d_floc_100 (coe v2)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_982
            (coe d_floc_100 (coe v2))))
      (coe
         d_grow'45'frame_1706 (coe v0) (coe v1) (coe d_falloc_102 (coe v2)))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v2)))
      (coe d_fret_106 (coe v2)) (coe d_fclosure_108 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.CCC.Machine.Flat.FlatMachine.flat-halt
d_flat'45'halt_1718 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_FlatState_86 -> T_FlatState_86
d_flat'45'halt_1718 ~v0 v1 = du_flat'45'halt_1718 v1
du_flat'45'halt_1718 :: T_FlatState_86 -> T_FlatState_86
du_flat'45'halt_1718 v0
  = coe
      C_mkFlatFull_112
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_984
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
            (coe d_floc_100 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_970
            (coe d_floc_100 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
            (coe d_floc_100 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_976
            (coe d_floc_100 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_978
            (coe d_floc_100 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_980
            (coe d_floc_100 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_982
            (coe d_floc_100 (coe v0))))
      (coe d_falloc_102 (coe v0)) (coe d_fpc_104 (coe v0))
      (coe d_fret_106 (coe v0)) (coe d_fclosure_108 (coe v0))
      (coe d_flink_110 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.do-call-at
d_do'45'call'45'at_1722 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> T_FlatState_86 -> T_FlatState_86
d_do'45'call'45'at_1722 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkFlatFull_112 (coe d_floc_100 (coe v3))
                  (coe d_enter'45'call_1244 (coe v0) (coe d_falloc_102 (coe v3)))
                  (coe v2)
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v3)))
                     (coe d_fret_106 (coe v3)))
                  (coe d_fclosure_108 (coe v3))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v3)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe (\ v2 -> coe du_flat'45'fault_128 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-call-code
d_do'45'call'45'code_1730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_86 -> T_FlatState_86
d_do'45'call'45'code_1730 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v5
               -> coe du_flat'45'fault_128 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v5
               -> coe du_flat'45'fault_128 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v5 v6 v7
               -> coe du_flat'45'fault_128 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v5
               -> coe
                    d_do'45'call'45'at_1722 v0
                    (d_find'45'thunk_260 (coe v0) (coe v1) (coe v5)) v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_flat'45'fault_128 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-call-sv
d_do'45'call'45'sv_1754 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_86 -> T_FlatState_86
d_do'45'call'45'sv_1754 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe du_flat'45'fault_128 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5
               -> coe
                    d_do'45'call'45'code_1730 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
                       (d_floc_100 (coe v3))
                       (MAlonzo.Code.Once.Memory.HeapAddress.d_sucHL_84 (coe v5)))
                    (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v4
        -> coe du_flat'45'fault_128 (coe v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
        -> coe du_flat'45'fault_128 (coe v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v4
        -> coe du_flat'45'fault_128 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.do-call
d_do'45'call_1778 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> T_FlatState_86
d_do'45'call_1778 v0 v1 v2
  = coe
      d_do'45'call'45'sv_1754 (coe v0) (coe v1)
      (coe d_fclosure_108 (coe v2)) (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.CallPost
d_CallPost_1788 a0 a1 a2 = ()
data T_CallPost_1788
  = C_cp'45'fault_1794 |
    C_cp'45'enter_1802 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 Integer
                       MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
-- Once.CCC.Machine.Flat.FlatMachine.callView
d_callView_1808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> T_CallPost_1788
d_callView_1808 v0 v1 v2
  = coe
      du_go'45'sv_1916 (coe v0) (coe v1) (coe v2)
      (coe d_fclosure_108 (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine._.go-at
d_go'45'at_1824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  Maybe Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CallPost_1788
d_go'45'at_1824 ~v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7 ~v8
  = du_go'45'at_1824 v3 v4 v5
du_go'45'at_1824 ::
  Maybe Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_CallPost_1788
du_go'45'at_1824 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe C_cp'45'enter_1802 v2 v3 v1
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_cp'45'fault_1794
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go-code
d_go'45'code_1864 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CallPost_1788
d_go'45'code_1864 v0 v1 ~v2 v3 v4 ~v5 ~v6
  = du_go'45'code_1864 v0 v1 v3 v4
du_go'45'code_1864 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_CallPost_1788
du_go'45'code_1864 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v5
               -> coe C_cp'45'fault_1794
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v5
               -> coe C_cp'45'fault_1794
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v5 v6 v7
               -> coe C_cp'45'fault_1794
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v5
               -> coe
                    du_go'45'at_1824
                    (coe d_find'45'thunk_260 (coe v0) (coe v1) (coe v5)) (coe v3)
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_cp'45'fault_1794
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.go-sv
d_go'45'sv_1916 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CallPost_1788
d_go'45'sv_1916 v0 v1 v2 v3 ~v4 = du_go'45'sv_1916 v0 v1 v2 v3
du_go'45'sv_1916 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_CallPost_1788
du_go'45'sv_1916 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe C_cp'45'fault_1794
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5
               -> coe
                    du_go'45'code_1864 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
                       (d_floc_100 (coe v2))
                       (MAlonzo.Code.Once.Memory.HeapAddress.d_sucHL_84 (coe v5)))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v4
        -> coe C_cp'45'fault_1794
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
        -> coe C_cp'45'fault_1794
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v4
        -> coe C_cp'45'fault_1794
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fault≢
d_fault'8802'_1940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_fault'8802'_1940 = erased
-- Once.CCC.Machine.Flat.FlatMachine.call-ok
d_call'45'ok_1952 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_call'45'ok_1952 v0 v1 v2 ~v3 = du_call'45'ok_1952 v0 v1 v2
du_call'45'ok_1952 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_call'45'ok_1952 v0 v1 v2
  = coe du_go_1970 (coe d_callView_1808 (coe v0) (coe v1) (coe v2))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_1970 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_CallPost_1788 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1970 ~v0 ~v1 ~v2 ~v3 v4 = du_go_1970 v4
du_go_1970 ::
  T_CallPost_1788 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1970 v0
  = case coe v0 of
      C_cp'45'fault_1794
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      C_cp'45'enter_1802 v1 v2 v3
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
d_ret'45'ok_1998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ret'45'ok_1998 ~v0 v1 v2 ~v3 = du_ret'45'ok_1998 v1 v2
du_ret'45'ok_1998 ::
  Integer -> T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ret'45'ok_1998 v0 v1
  = coe du_go_2014 (coe du_retView_1576 (coe v0) (coe v1))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_2014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_RetPost_1558 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_2014 ~v0 ~v1 ~v2 ~v3 v4 = du_go_2014 v4
du_go_2014 ::
  T_RetPost_1558 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_2014 v0
  = case coe v0 of
      C_rp'45'fault_1564
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      C_rp'45'ret_1570 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased))
             erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.straight-pass
d_straight'45'pass_2032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_straight'45'pass_2032 = erased
-- Once.CCC.Machine.Flat.FlatMachine.load-go
d_load'45'go_2048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3510 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'go_2048 = erased
-- Once.CCC.Machine.Flat.FlatMachine.store-go
d_store'45'go_2066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3502 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'go_2066 = erased
-- Once.CCC.Machine.Flat.FlatMachine.straight-ok
d_straight'45'ok_2082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_straight'45'ok_2082 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_2096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_2096 = erased
-- Once.CCC.Machine.Flat.FlatMachine.slot-in
d_slot'45'in_2112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'in_2112 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6
  = du_slot'45'in_2112 v4
du_slot'45'in_2112 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'in_2112 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
      (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine.slot-ok-in
d_slot'45'ok'45'in_2136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'ok'45'in_2136 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.T-true
d_T'45'true_2156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_948 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_T'45'true_2156 = erased
-- Once.CCC.Machine.Flat.FlatMachine.StraightPost
d_StraightPost_2164 a0 a1 a2 = ()
data T_StraightPost_2164 = C_sp'45'fault_2170 | C_sp'45'go_2172
-- Once.CCC.Machine.Flat.FlatMachine.straightView
d_straightView_2178 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 -> T_StraightPost_2164
d_straightView_2178 v0 v1 v2
  = coe
      du_go_2190
      (coe
         d_gate'45'ok_1134 (coe v0) (coe v1) (coe d_floc_100 (coe v2))
         (coe d_falloc_102 (coe v2)))
-- Once.CCC.Machine.Flat.FlatMachine._.go
d_go_2190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_StraightPost_2164
d_go_2190 ~v0 ~v1 ~v2 v3 ~v4 = du_go_2190 v3
du_go_2190 :: Bool -> T_StraightPost_2164
du_go_2190 v0
  = if coe v0 then coe C_sp'45'go_2172 else coe C_sp'45'fault_2170
-- Once.CCC.Machine.Flat.FlatMachine.do-save-closure
d_do'45'save'45'closure_2198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_FlatState_86 -> T_FlatState_86
d_do'45'save'45'closure_2198 ~v0 v1
  = du_do'45'save'45'closure_2198 v1
du_do'45'save'45'closure_2198 :: T_FlatState_86 -> T_FlatState_86
du_do'45'save'45'closure_2198 v0
  = coe
      C_mkFlatFull_112 (coe d_floc_100 (coe v0))
      (coe d_falloc_102 (coe v0))
      (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v0)))
      (coe d_fret_106 (coe v0))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
            (coe d_floc_100 (coe v0)))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      (coe d_flink_110 (coe v0))
-- Once.CCC.Machine.Flat.FlatMachine.save-closure-at
d_save'45'closure'45'at_2202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> T_FlatState_86 -> T_FlatState_86
d_save'45'closure'45'at_2202 ~v0 v1 v2
  = du_save'45'closure'45'at_2202 v1 v2
du_save'45'closure'45'at_2202 ::
  Bool -> T_FlatState_86 -> T_FlatState_86
du_save'45'closure'45'at_2202 v0 v1
  = if coe v0
      then coe du_do'45'save'45'closure_2198 (coe v1)
      else coe
             du_flat'45'fault_128
             (coe
                C_mkFlatFull_112 (coe d_floc_100 (coe v1))
                (coe d_falloc_102 (coe v1))
                (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v1)))
                (coe d_fret_106 (coe v1)) (coe d_fclosure_108 (coe v1))
                (coe d_flink_110 (coe v1)))
-- Once.CCC.Machine.Flat.FlatMachine.save-keeps
d_save'45'keeps_2214 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_FlatState_86 -> ()) ->
  Bool -> T_FlatState_86 -> AgdaAny -> AgdaAny -> AgdaAny
d_save'45'keeps_2214 ~v0 ~v1 v2 ~v3 v4 v5
  = du_save'45'keeps_2214 v2 v4 v5
du_save'45'keeps_2214 :: Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_save'45'keeps_2214 v0 v1 v2 = if coe v0 then coe v1 else coe v2
-- Once.CCC.Machine.Flat.FlatMachine.flat-exec-instr
d_flat'45'exec'45'instr_2232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> T_FlatState_86
d_flat'45'exec'45'instr_2232 v0 v1
  = let v2
          = \ v2 v3 ->
              d_flat'45'step'45'straight_1158 (coe v0) (coe v1) (coe v3) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3536
           -> coe (\ v3 v4 -> d_do'45'call_1778 (coe v0) (coe v3) (coe v4))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3544
           -> coe
                (\ v3 v4 ->
                   coe
                     du_save'45'closure'45'at_2202
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1126 (coe v0)
                        (coe d_floc_100 (coe v4))
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                     (coe v4))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3548 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_788
                  -> coe
                       (\ v4 v5 ->
                          d_do'45'nz_1226
                            (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
                                  (coe d_floc_100 (coe v5)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v5))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_790
                  -> coe
                       (\ v4 v5 ->
                          d_flat'45'step'45'straight_1158 (coe v0) (coe v1) (coe v5))
                _ -> coe v2
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3550 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3450 v4
                  -> coe
                       (\ v5 v6 ->
                          coe
                            C_mkFlatFull_112 (coe d_floc_100 (coe v6))
                            (coe d_falloc_102 (coe v6))
                            (coe addInt (coe (1 :: Integer)) (coe d_fpc_104 (coe v6)))
                            (coe d_fret_106 (coe v6)) (coe d_fclosure_108 (coe v6))
                            (coe d_flink_110 (coe v6)))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3452 v4
                  -> coe
                       (\ v5 v6 ->
                          coe
                            du_do'45'jump_948 (d_find'45'label_188 (coe v0) (coe v5) (coe v4))
                            v6)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3454 v4
                  -> coe
                       (\ v5 v6 ->
                          d_do'45'branch'45'test_994
                            (coe v0)
                            (coe
                               du_tag'45'test_132
                               (coe
                                  d_flat'45'read'45'tag_142 (coe v0) (coe d_falloc_102 (coe v6))
                                  (coe d_floc_100 (coe v6))))
                            (coe v4) (coe v5) (coe v6))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3456 v4 v5 v6
                  -> coe
                       (\ v7 v8 ->
                          d_do'45'branch'45'test_994
                            (coe v0)
                            (coe
                               du_polar_974 (coe v5)
                               (coe
                                  d_reg'45'test_980 (coe v0) (coe d_floc_100 (coe v8)) (coe v4)))
                            (coe v6) (coe v7) (coe v8))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3458 v4 v5
                  -> coe (\ v6 v7 -> d_do'45'thunk_1712 (coe v0) (coe v5) (coe v7))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3460 v4
                  -> coe
                       (\ v5 v6 ->
                          coe du_do'45'ret_1438 (coe v4) (coe d_fret_106 (coe v6)) (coe v6))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3462 v4
                  -> coe
                       (\ v5 v6 ->
                          coe
                            d_do'45'call'45'at_1722 v0
                            (d_find'45'fn_266 (coe v0) (coe v5) (coe v4)) v6)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3464 v4 v5
                  -> coe (\ v6 v7 -> d_do'45'thunk_1712 (coe v0) (coe v4) (coe v7))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3466
                  -> coe
                       (\ v4 v5 ->
                          coe
                            C_mkFlatFull_112
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_984
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
                                  (coe d_floc_100 (coe v5)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_970
                                  (coe d_floc_100 (coe v5)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
                                  (coe d_floc_100 (coe v5)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_976
                                  (coe d_floc_100 (coe v5)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_980
                                  (coe d_floc_100 (coe v5)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_982
                                  (coe d_floc_100 (coe v5))))
                            (coe d_falloc_102 (coe v5)) (coe d_fpc_104 (coe v5))
                            (coe d_fret_106 (coe v5)) (coe d_fclosure_108 (coe v5))
                            (coe d_flink_110 (coe v5)))
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.Shifted
d_Shifted_2294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_86 -> T_FlatState_86 -> ()
d_Shifted_2294 = erased
-- Once.CCC.Machine.Flat.FlatMachine.ProgFree
d_ProgFree_2306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 -> ()
d_ProgFree_2306 = erased
-- Once.CCC.Machine.Flat.FlatMachine.shifted-straight
d_shifted'45'straight_2316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'straight_2316 v0 ~v1 v2 ~v3 v4 v5
  = du_shifted'45'straight_2316 v0 v2 v4 v5
du_shifted'45'straight_2316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'straight_2316 v0 v1 v2 v3
  = coe
      du_at_2334
      (coe
         d_gate'45'ok_1134 (coe v0) (coe v1) (coe d_floc_100 (coe v2))
         (coe d_falloc_102 (coe v2)))
      (coe v3)
-- Once.CCC.Machine.Flat.FlatMachine._.at
d_at_2334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_2334 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_at_2334 v6 v7
du_at_2334 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_2334 v0 v1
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
d_shifted'45'label_2378 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'label_2378 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'label_2378 v4
du_shifted'45'label_2378 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'label_2378 v0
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
d_shifted'45'leave_2404 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'leave_2404 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'leave_2404 v4
du_shifted'45'leave_2404 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'leave_2404 v0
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
d_shifted'45'thunk_2434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'thunk_2434 ~v0 ~v1 ~v2 ~v3 ~v4 v5
  = du_shifted'45'thunk_2434 v5
du_shifted'45'thunk_2434 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'thunk_2434 v0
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
d_shifted'45'ret'45'aux_2474 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'ret'45'aux_2474 ~v0 ~v1 v2 ~v3 v4 v5 ~v6 v7 ~v8
  = du_shifted'45'ret'45'aux_2474 v2 v4 v5 v7
du_shifted'45'ret'45'aux_2474 ::
  Integer ->
  [Integer] ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'ret'45'aux_2474 v0 v1 v2 v3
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
                                            du_to_2534 erased erased erased erased erased erased
                                            (coe
                                               eqInt (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1412
                                                  (coe d_falloc_102 (coe v2)))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.to
d_to_2534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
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
d_to_2534 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12 v13 ~v14
          ~v15
  = du_to_2534 v7 v8 v9 v10 v11 v12 v13
du_to_2534 ::
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_to_2534 v0 v1 v2 v3 v4 v5 v6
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
d_shifted'45'ret_2548 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'ret_2548 ~v0 ~v1 v2 v3 v4 v5
  = du_shifted'45'ret_2548 v2 v3 v4 v5
du_shifted'45'ret_2548 ::
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'ret_2548 v0 v1 v2 v3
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
                                     du_shifted'45'ret'45'aux_2474 (coe v0)
                                     (coe d_fret_106 (coe v2)) (coe v1) (coe v3))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-jump
d_shifted'45'jump_2574 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe Integer ->
  Maybe Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'jump_2574 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 ~v7
  = du_shifted'45'jump_2574 v3 v6
du_shifted'45'jump_2574 ::
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'jump_2574 v0 v1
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
d_shifted'45'branch_2632 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Bool ->
  Bool ->
  Maybe Integer ->
  Maybe Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'branch_2632 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_shifted'45'branch_2632 v2 v5 v8
du_shifted'45'branch_2632 ::
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'branch_2632 v0 v1 v2
  = if coe v0
      then coe du_shifted'45'jump_2574 (coe v1) (coe v2)
      else coe du_shifted'45'label_2378 (coe v2)
-- Once.CCC.Machine.Flat.FlatMachine.shifted-frame
d_shifted'45'frame_2670 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1282) ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'frame_2670 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6
  = du_shifted'45'frame_2670 v6
du_shifted'45'frame_2670 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'frame_2670 v0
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
d_shifted'45'save'45'closure_2708 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'save'45'closure_2708 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'save'45'closure_2708 v4
du_shifted'45'save'45'closure_2708 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'save'45'closure_2708 v0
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
d_shifted'45'halt_2736 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'halt_2736 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'halt_2736 v4
du_shifted'45'halt_2736 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'halt_2736 v0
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
d_shifted'45'fault_2764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'fault_2764 ~v0 ~v1 ~v2 ~v3 v4
  = du_shifted'45'fault_2764 v4
du_shifted'45'fault_2764 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'fault_2764 v0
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
-- Once.CCC.Machine.Flat.FlatMachine.shifted-call-at
d_shifted'45'call'45'at_2798 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe Integer ->
  Maybe Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'call'45'at_2798 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 ~v7
  = du_shifted'45'call'45'at_2798 v3 v6
du_shifted'45'call'45'at_2798 ::
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'call'45'at_2798 v0 v1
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
        -> coe du_shifted'45'fault_2764 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-call-code
d_shifted'45'call'45'code_2846 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'call'45'code_2846 v0 ~v1 v2 ~v3 v4 ~v5 ~v6 ~v7 v8
  = du_shifted'45'call'45'code_2846 v0 v2 v4 v8
du_shifted'45'call'45'code_2846 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'call'45'code_2846 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v5
               -> coe du_shifted'45'fault_2764 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v5
               -> coe du_shifted'45'fault_2764 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v5 v6 v7
               -> coe du_shifted'45'fault_2764 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v5
               -> coe
                    du_shifted'45'call'45'at_2798
                    (coe d_find'45'thunk_260 (coe v0) (coe v2) (coe v5)) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_shifted'45'fault_2764 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-call-sv
d_shifted'45'call'45'sv_2928 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'call'45'sv_2928 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 v8
  = du_shifted'45'call'45'sv_2928 v0 v2 v4 v5 v8
du_shifted'45'call'45'sv_2928 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'call'45'sv_2928 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v5
        -> case coe v5 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
               -> coe du_shifted'45'fault_2764 (coe v4)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
               -> coe
                    seq (coe v4)
                    (coe
                       du_shifted'45'call'45'code_2846 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
                          (d_floc_100 (coe v3))
                          (MAlonzo.Code.Once.Memory.HeapAddress.d_sucHL_84 (coe v6)))
                       (coe v2) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v5
        -> coe du_shifted'45'fault_2764 (coe v4)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v5 v6 v7
        -> coe du_shifted'45'fault_2764 (coe v4)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v5
        -> coe du_shifted'45'fault_2764 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-call-closure
d_shifted'45'call'45'closure_3014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'call'45'closure_3014 v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7
  = du_shifted'45'call'45'closure_3014 v0 v3 v4 v7
du_shifted'45'call'45'closure_3014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'call'45'closure_3014 v0 v1 v2 v3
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
                                     du_shifted'45'call'45'sv_2928 (coe v0)
                                     (coe d_fclosure_108 (coe v2)) (coe v1) (coe v2) (coe v3))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-test
d_shifted'45'test_3052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Maybe Bool ->
  Maybe Bool ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'test_3052 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11
  = du_shifted'45'test_3052 v0 v2 v4 v5 v9
du_shifted'45'test_3052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Maybe Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'test_3052 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_shifted'45'branch_2632 (coe v5)
             (coe d_find'45'label_188 (coe v0) (coe v2) (coe v1)) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_shifted'45'fault_2764 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-nz
d_shifted'45'nz_3096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'nz_3096 v0 ~v1 v2 ~v3 v4 v5
  = du_shifted'45'nz_3096 v0 v2 v4 v5
du_shifted'45'nz_3096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'nz_3096 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v4
        -> coe
             du_shifted'45'fault_2764 (coe du_shifted'45'label_2378 (coe v3))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v4
        -> coe
             du_shifted'45'fault_2764 (coe du_shifted'45'label_2378 (coe v3))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
        -> case coe v5 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    du_shifted'45'straight_2316 (coe v0)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3548
                       (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_788))
                    (coe v2) (coe v3)
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe
                    du_shifted'45'fault_2764 (coe du_shifted'45'label_2378 (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v4
        -> coe
             du_shifted'45'fault_2764 (coe du_shifted'45'label_2378 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.shifted-save-at
d_shifted'45'save'45'at_3146 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Bool ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'save'45'at_3146 ~v0 ~v1 v2 ~v3 ~v4 v5
  = du_shifted'45'save'45'at_3146 v2 v5
du_shifted'45'save'45'at_3146 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'save'45'at_3146 v0 v1
  = if coe v0
      then coe du_shifted'45'save'45'closure_2708 (coe v1)
      else coe
             du_shifted'45'fault_2764 (coe du_shifted'45'label_2378 (coe v1))
-- Once.CCC.Machine.Flat.FlatMachine.shifted-instr
d_shifted'45'instr_3184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'instr_3184 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 v9
  = du_shifted'45'instr_3184 v0 v2 v4 v5 v6 v9
du_shifted'45'instr_3184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'instr_3184 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3532 v6 v7
        -> coe
             du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3534 v6 v7
        -> coe
             du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3536
        -> coe
             du_shifted'45'call'45'closure_3014 (coe v0) (coe v2) (coe v3)
             (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3542 v6 v7 v8
        -> coe
             du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3544
        -> coe
             seq (coe v5)
             (coe
                du_shifted'45'save'45'at_3146
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1126 (coe v0)
                   (coe d_floc_100 (coe v4))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                (coe v5))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3546 v6 v7
        -> coe
             du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3548 v6
        -> case coe v6 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_788
               -> coe
                    seq (coe v5)
                    (coe
                       du_shifted'45'nz_3096 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
                             (coe d_floc_100 (coe v4)))
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                       (coe v4) (coe v5))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_790
               -> coe
                    du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_796 v7 v8 v9 v10 v11
               -> coe
                    du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3550 v6
        -> case coe v6 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3450 v7
               -> coe du_shifted'45'label_2378 (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3452 v7
               -> coe
                    du_shifted'45'jump_2574
                    (coe d_find'45'label_188 (coe v0) (coe v2) (coe v7)) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3454 v7
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> coe
                           seq (coe v9)
                           (coe
                              du_shifted'45'test_3052 (coe v0) (coe v7) (coe v2)
                              (coe
                                 du_tag'45'test_132
                                 (coe
                                    d_flat'45'read'45'tag_142 (coe v0) (coe d_falloc_102 (coe v3))
                                    (coe d_floc_100 (coe v3))))
                              (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3456 v7 v8 v9
               -> coe
                    seq (coe v5)
                    (coe
                       du_shifted'45'test_3052 (coe v0) (coe v9) (coe v2)
                       (coe
                          du_polar_974 (coe v8)
                          (coe
                             d_reg'45'test_980 (coe v0) (coe d_floc_100 (coe v3)) (coe v7)))
                       (coe v5))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3458 v7 v8
               -> coe du_shifted'45'thunk_2434 (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3460 v7
               -> coe du_shifted'45'ret_2548 (coe v7) (coe v3) (coe v4) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3462 v7
               -> coe
                    du_shifted'45'call'45'at_2798
                    (coe d_find'45'fn_266 (coe v0) (coe v2) (coe v7)) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3464 v7 v8
               -> coe du_shifted'45'thunk_2434 (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3466
               -> coe du_shifted'45'leave_2404 (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3552 v6
        -> coe
             du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3554 v6
        -> coe
             du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3556 v6
        -> coe
             du_shifted'45'straight_2316 (coe v0) (coe v1) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.flat-exec-instr-prog-irrelevant
d_flat'45'exec'45'instr'45'prog'45'irrelevant_3528 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'prog'45'irrelevant_3528 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-call-code-prefix
d_do'45'call'45'code'45'prefix_3666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'code'45'prefix_3666 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-call-sv-prefix
d_do'45'call'45'sv'45'prefix_3714 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'sv'45'prefix_3714 = erased
-- Once.CCC.Machine.Flat.FlatMachine.do-call-prefix
d_do'45'call'45'prefix_3758 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_do'45'call'45'prefix_3758 = erased
-- Once.CCC.Machine.Flat.FlatMachine.test-prefix
d_test'45'prefix_3778 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_test'45'prefix_3778 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flat-exec-instr-prefix
d_flat'45'exec'45'instr'45'prefix_3816 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'exec'45'instr'45'prefix_3816 = erased
-- Once.CCC.Machine.Flat.FlatMachine.shift
d_shift_3972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_86 -> T_FlatState_86
d_shift_3972 ~v0 v1 v2 = du_shift_3972 v1 v2
du_shift_3972 :: Integer -> T_FlatState_86 -> T_FlatState_86
du_shift_3972 v0 v1
  = coe
      C_mkFlatFull_112 (coe d_floc_100 (coe v1))
      (coe d_falloc_102 (coe v1))
      (coe addInt (coe d_fpc_104 (coe v1)) (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22 (coe addInt (coe v0))
         (coe d_fret_106 (coe v1)))
      (coe d_fclosure_108 (coe v1))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_map_64 (addInt (coe v0))
         (d_flink_110 (coe v1)))
-- Once.CCC.Machine.Flat.FlatMachine.shifted-shift
d_shifted'45'shift_3986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shifted'45'shift_3986 ~v0 ~v1 ~v2 = du_shifted'45'shift_3986
du_shifted'45'shift_3986 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shifted'45'shift_3986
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
d_shifted'45'eq_3998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shifted'45'eq_3998 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-jump
d_flink'45'do'45'jump_4006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'jump_4006 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-branch
d_flink'45'do'45'branch_4020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'branch_4020 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-branch-test
d_flink'45'do'45'branch'45'test_4042 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'branch'45'test_4042 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-nz
d_flink'45'do'45'nz_4062 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'nz_4062 = erased
-- Once.CCC.Machine.Flat.FlatMachine.flink-do-ret
d_flink'45'do'45'ret_4080 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [Integer] ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flink'45'do'45'ret_4080 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.to
d_to_4100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  T_FlatState_86 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_to_4100 = erased
-- Once.CCC.Machine.Flat.FlatMachine.FlinkView
d_FlinkView_4104 a0 a1 = ()
data T_FlinkView_4104
  = C_fv'45'call_4108 |
    C_fv'45'call'45'fn_4112 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 |
    C_fv'45'thunk_4118 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
                       Integer |
    C_fv'45'start_4124 Integer Integer | C_fv'45'pres_4130
-- Once.CCC.Machine.Flat.FlatMachine.flinkView
d_flinkView_4134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlinkView_4104
d_flinkView_4134 ~v0 v1 = du_flinkView_4134 v1
du_flinkView_4134 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  T_FlinkView_4104
du_flinkView_4134 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3532 v1 v2
        -> coe C_fv'45'pres_4130
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3534 v1 v2
        -> coe C_fv'45'pres_4130
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3536
        -> coe C_fv'45'call_4108
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3542 v1 v2 v3
        -> coe C_fv'45'pres_4130
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3544
        -> coe C_fv'45'pres_4130
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3546 v1 v2
        -> coe C_fv'45'pres_4130
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3548 v1
        -> coe seq (coe v1) (coe C_fv'45'pres_4130)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3550 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3450 v2
               -> coe C_fv'45'pres_4130
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3452 v2
               -> coe C_fv'45'pres_4130
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3454 v2
               -> coe C_fv'45'pres_4130
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3456 v2 v3 v4
               -> coe C_fv'45'pres_4130
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3458 v2 v3
               -> coe C_fv'45'thunk_4118 v2 v3
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3460 v2
               -> coe C_fv'45'pres_4130
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3462 v2
               -> coe C_fv'45'call'45'fn_4112 v2
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3464 v2 v3
               -> coe C_fv'45'start_4124 v2 v3
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3466
               -> coe C_fv'45'pres_4130
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3552 v1
        -> coe C_fv'45'pres_4130
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3554 v1
        -> coe C_fv'45'pres_4130
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3556 v1
        -> coe C_fv'45'pres_4130
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.slot-straight
d_slot'45'straight_4254 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'straight_4254 = erased
-- Once.CCC.Machine.Flat.FlatMachine.slot-gate-ok
d_slot'45'gate'45'ok_4308 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'gate'45'ok_4308 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6
  = du_slot'45'gate'45'ok_4308 v4
du_slot'45'gate'45'ok_4308 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'gate'45'ok_4308 v0 = coe du_slot'45'in_2112 (coe v0)
-- Once.CCC.Machine.Flat.FlatMachine.slot-go
d_slot'45'go_4330 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'go_4330 = erased
-- Once.CCC.Machine.Flat.FlatMachine.slot-go-ok
d_slot'45'go'45'ok_4350 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'go'45'ok_4350 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.nf′
d_nf'8242'_4366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nf'8242'_4366 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat
d_exec'45'flat_4372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> T_FlatState_86
d_exec'45'flat_4372 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_step'45'dispatch_4374 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_974
                   (coe d_floc_100 (coe v3)))
                (coe v4) (coe v2) (coe v3))
-- Once.CCC.Machine.Flat.FlatMachine.step-dispatch
d_step'45'dispatch_4374 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> T_FlatState_86
d_step'45'dispatch_4374 v0 v1 v2 v3 v4
  = if coe v1
      then coe v4
      else coe
             d_fetch'45'dispatch_4376 v0
             (coe du_fetch_272 (coe v3) (coe d_fpc_104 (coe v4))) v2 v3 v4
-- Once.CCC.Machine.Flat.FlatMachine.fetch-dispatch
d_fetch'45'dispatch_4376 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> T_FlatState_86
d_fetch'45'dispatch_4376 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 v5 ->
                d_exec'45'flat_4372
                  (coe v0) (coe v3) (coe v4)
                  (coe d_flat'45'exec'45'instr_2232 v0 v2 v4 v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 v3 v4 ->
                coe
                  C_mkFlatFull_112
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_984
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_968
                        (coe d_floc_100 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_970
                        (coe d_floc_100 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_972
                        (coe d_floc_100 (coe v4)))
                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_976
                        (coe d_floc_100 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_978
                        (coe d_floc_100 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_980
                        (coe d_floc_100 (coe v4)))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_982
                        (coe d_floc_100 (coe v4))))
                  (coe d_falloc_102 (coe v4)) (coe d_fpc_104 (coe v4))
                  (coe d_fret_106 (coe v4)) (coe d_fclosure_108 (coe v4))
                  (coe d_flink_110 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-reloc
d_exec'45'flat'45'reloc_4422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'flat'45'reloc_4422 v0 v1 v2 v3 v4 v5 ~v6 ~v7 v8
  = du_exec'45'flat'45'reloc_4422 v0 v1 v2 v3 v4 v5 v8
du_exec'45'flat'45'reloc_4422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'flat'45'reloc_4422 v0 v1 v2 v3 v4 v5 v6
  = case coe v1 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                seq (coe v6)
                (coe
                   du_reloc'45'step_4444 (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_974
                      (coe d_floc_100 (coe v4)))
                   (coe v7) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)))
-- Once.CCC.Machine.Flat.FlatMachine.reloc-step
d_reloc'45'step_4444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_reloc'45'step_4444 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8 v9
  = du_reloc'45'step_4444 v0 v1 v2 v3 v4 v5 v6 v9
du_reloc'45'step_4444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_reloc'45'step_4444 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v1
      then coe v7
      else (case coe v7 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                -> case coe v9 of
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                       -> coe
                            seq (coe v11)
                            (coe
                               du_reloc'45'fetch_4466 (coe v0)
                               (coe
                                  du_fetch_272
                                  (coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v4))
                                  (coe d_fpc_104 (coe v5)))
                               (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7))
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.Flat.FlatMachine.reloc-fetch
d_reloc'45'fetch_4466 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_reloc'45'fetch_4466 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8 v9
  = du_reloc'45'fetch_4466 v0 v1 v2 v3 v4 v5 v6 v9
du_reloc'45'fetch_4466 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_reloc'45'fetch_4466 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             du_exec'45'flat'45'reloc_4422 (coe v0) (coe v2) (coe v3) (coe v4)
             (coe
                d_flat'45'exec'45'instr_2232 v0 v8
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v4))
                v5)
             (coe d_flat'45'exec'45'instr_2232 v0 v8 v4 v6)
             (coe
                du_shifted'45'instr_3184 (coe v0) (coe v8) (coe v4) (coe v5)
                (coe v6) (coe v7))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_shifted'45'halt_2736 (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-halted
d_exec'45'flat'45'halted_4566 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'halted_4566 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-step
d_exec'45'flat'45'step_4590 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'step_4590 = erased
-- Once.CCC.Machine.Flat.FlatMachine.≡ᵇ-true
d_'8801''7495''45'true_4616 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'true_4616 = erased
-- Once.CCC.Machine.Flat.FlatMachine.lab-eq
d_lab'45'eq_4628 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lab'45'eq_4628 = erased
-- Once.CCC.Machine.Flat.FlatMachine._.just-inj
d_just'45'inj_4644 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_4644 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fl-go-lands
d_fl'45'go'45'lands_4658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fl'45'go'45'lands_4658 v0 v1 v2 v3 v4 ~v5
  = du_fl'45'go'45'lands_4658 v0 v1 v2 v3 v4
du_fl'45'go'45'lands_4658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fl'45'go'45'lands_4658 v0 v1 v2 v3 v4
  = case coe v1 of
      (:) v5 v6
        -> coe
             du_go_4710 (coe v0) (coe v6) (coe v2) (coe v3) (coe v4)
             (coe du_label'45'of'63'_148 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._.step
d_step_4686 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_4686 v0 ~v1 v2 v3 v4 ~v5 ~v6 v7 ~v8
  = du_step_4686 v0 v2 v3 v4 v7
du_step_4686 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_step_4686 v0 v1 v2 v3 v4
  = let v5
          = coe
              du_fl'45'go'45'lands_4658 (coe v0) (coe v1) (coe v2)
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
d_go_4710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_4710 v0 ~v1 v2 v3 v4 v5 ~v6 v7 ~v8 ~v9
  = du_go_4710 v0 v2 v3 v4 v5 v7
du_go_4710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_4710 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_match_4734 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v6)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_step_4686 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine._._.match
d_match_4734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_match_4734 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 v10 ~v11 ~v12
  = du_match_4734 v0 v4 v5 v6 v7 v10
du_match_4734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_match_4734 v0 v1 v2 v3 v4 v5
  = if coe v5
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
      else coe du_step_4686 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.CCC.Machine.Flat.FlatMachine._._._.just-inj
d_just'45'inj_4748 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_4748 = erased
-- Once.CCC.Machine.Flat.FlatMachine.find-label-lands
d_find'45'label'45'lands_4774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'label'45'lands_4774 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-offend
d_exec'45'flat'45'offend_4812 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'offend_4812 = erased
-- Once.CCC.Machine.Flat.FlatMachine.StraightStep
d_StraightStep_4832 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 -> ()
d_StraightStep_4832 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-straight-step
d_exec'45'flat'45'straight'45'step_4848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  ([MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
   T_FlatState_86 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'straight'45'step_4848 = erased
-- Once.CCC.Machine.Flat.FlatMachine.Straight
d_Straight_4864 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] -> ()
d_Straight_4864 = erased
-- Once.CCC.Machine.Flat.FlatMachine.fetch-All
d_fetch'45'All_4874 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
   ()) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_fetch'45'All_4874 ~v0 ~v1 v2 v3 ~v4 v5 ~v6
  = du_fetch'45'All_4874 v2 v3 v5
du_fetch'45'All_4874 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> AgdaAny
du_fetch'45'All_4874 v0 v1 v2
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
                         -> coe du_fetch'45'All_4874 (coe v4) (coe v5) (coe v9)
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Flat.FlatMachine.fetch-Straight
d_fetch'45'Straight_4898 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45'Straight_4898 = erased
-- Once.CCC.Machine.Flat.FlatMachine.exec-flat-invariant
d_exec'45'flat'45'invariant_4920 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (T_FlatState_86 -> AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
   ()) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
   T_FlatState_86 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (T_FlatState_86 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  T_FlatState_86 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'flat'45'invariant_4920 = erased

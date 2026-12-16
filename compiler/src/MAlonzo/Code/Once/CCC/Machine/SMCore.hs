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

module MAlonzo.Code.Once.CCC.Machine.SMCore where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Allocator.AbstractInstance
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.Contract
import qualified MAlonzo.Code.Once.Float.Word
import qualified MAlonzo.Code.Once.IR.Semantics.Boundary
import qualified MAlonzo.Code.Once.IR.Semantics.Event
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Once.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.CCC.Machine.SMCore.HeapRegion
d_HeapRegion_16 = ()
data T_HeapRegion_16
  = C_heap'45'region_26 MAlonzo.Code.Once.Memory.HeapAddress.T_HeapRef_8
                        Integer
-- Once.CCC.Machine.SMCore.HeapRegion.region-ref
d_region'45'ref_22 ::
  T_HeapRegion_16 -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapRef_8
d_region'45'ref_22 v0
  = case coe v0 of
      C_heap'45'region_26 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.HeapRegion.region-size
d_region'45'size_24 :: T_HeapRegion_16 -> Integer
d_region'45'size_24 v0
  = case coe v0 of
      C_heap'45'region_26 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.InRegion
d_InRegion_28 a0 a1 = ()
newtype T_InRegion_28
  = C_in'45'region_36 MAlonzo.Code.Data.Nat.Base.T__'8804'__22
-- Once.CCC.Machine.SMCore.HeapOwnership
d_HeapOwnership_38 :: ()
d_HeapOwnership_38 = erased
-- Once.CCC.Machine.SMCore.OutsideOwned
d_OutsideOwned_40 a0 a1 = ()
data T_OutsideOwned_40
  = C_outside'45'nil_44 |
    C_outside'45'cons_52 MAlonzo.Code.Data.Sum.Base.T__'8846'__30
                         T_OutsideOwned_40
-- Once.CCC.Machine.SMCore.AbstractReg
d_AbstractReg_54 = ()
data T_AbstractReg_54 = C_Input1_56 | C_Output_58 | C_Gp_60 Integer
-- Once.CCC.Machine.SMCore.StoredValue
d_StoredValue_64 a0 = ()
data T_StoredValue_64
  = C_SV'45'Ptr_68 MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 |
    C_SV'45'Tag_70 Integer |
    C_SV'45'Lit_74 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                   MAlonzo.Code.Once.Type.T_FitsInReg_24 AgdaAny |
    C_SV'45'Code_76 MAlonzo.Code.Once.CCC.Label.T_LabelId_6
-- Once.CCC.Machine.SMCore.sucLoc
d_sucLoc_80 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_sucLoc_80 ~v0 v1 = du_sucLoc_80 v1
du_sucLoc_80 ::
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_sucLoc_80 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 (coe v1)
             (coe addInt (coe (1 :: Integer)) (coe v2))
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v1
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
             (coe MAlonzo.Code.Once.Memory.HeapAddress.d_sucHL_84 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.offsetLoc
d_offsetLoc_90 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_offsetLoc_90 ~v0 v1 v2 = du_offsetLoc_90 v1 v2
du_offsetLoc_90 ::
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_offsetLoc_90 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 (coe v2)
             (coe addInt (coe v1) (coe v3))
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
             (coe
                MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90 (coe v2)
                (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.StackMem
d_StackMem_104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_StackMem_104 = erased
-- Once.CCC.Machine.SMCore.HeapMem
d_HeapMem_110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_HeapMem_110 = erased
-- Once.CCC.Machine.SMCore.gp-inj
d_gp'45'inj_118 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'inj_118 = erased
-- Once.CCC.Machine.SMCore._≟R_
d__'8799'R__120 ::
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799'R__120 v0 v1
  = case coe v0 of
      C_Input1_56
        -> case coe v1 of
             C_Input1_56
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased)
             C_Output_58
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C_Gp_60 v2
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Output_58
        -> case coe v1 of
             C_Input1_56
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C_Output_58
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased)
             C_Gp_60 v2
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Gp_60 v2
        -> case coe v1 of
             C_Input1_56
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C_Output_58
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C_Gp_60 v3
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                    erased erased
                    (coe
                       MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers
d_Registers_128 a0 = ()
data T_Registers_128
  = C_mkRegs_156 T_StoredValue_64 T_StoredValue_64
                 (Integer -> T_StoredValue_64) (Integer -> Bool) Bool Bool
-- Once.CCC.Machine.SMCore.Registers.input1
d_input1_144 :: T_Registers_128 -> T_StoredValue_64
d_input1_144 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.output
d_output_146 :: T_Registers_128 -> T_StoredValue_64
d_output_146 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.gp
d_gp_148 :: T_Registers_128 -> Integer -> T_StoredValue_64
d_gp_148 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.gp-ok
d_gp'45'ok_150 :: T_Registers_128 -> Integer -> Bool
d_gp'45'ok_150 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.in1-ok
d_in1'45'ok_152 :: T_Registers_128 -> Bool
d_in1'45'ok_152 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.out-ok
d_out'45'ok_154 :: T_Registers_128 -> Bool
d_out'45'ok_154 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.gp-upd
d_gp'45'upd_160 ::
  () ->
  Integer -> AgdaAny -> (Integer -> AgdaAny) -> Integer -> AgdaAny
d_gp'45'upd_160 ~v0 v1 v2 v3 v4 = du_gp'45'upd_160 v1 v2 v3 v4
du_gp'45'upd_160 ::
  Integer -> AgdaAny -> (Integer -> AgdaAny) -> Integer -> AgdaAny
du_gp'45'upd_160 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v3) (coe v0)) (coe v1) (coe v2 v3)
-- Once.CCC.Machine.SMCore.readReg
d_readReg_172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_AbstractReg_54 -> T_StoredValue_64
d_readReg_172 ~v0 v1 v2 = du_readReg_172 v1 v2
du_readReg_172 ::
  T_Registers_128 -> T_AbstractReg_54 -> T_StoredValue_64
du_readReg_172 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe d_input1_144 (coe v0)
      C_Output_58 -> coe d_output_146 (coe v0)
      C_Gp_60 v2 -> coe d_gp_148 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.writeReg
d_writeReg_184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 -> T_StoredValue_64 -> T_Registers_128
d_writeReg_184 ~v0 v1 v2 = du_writeReg_184 v1 v2
du_writeReg_184 ::
  T_Registers_128 ->
  T_AbstractReg_54 -> T_StoredValue_64 -> T_Registers_128
du_writeReg_184 v0 v1
  = case coe v1 of
      C_Input1_56
        -> coe
             (\ v2 ->
                coe
                  C_mkRegs_156 (coe v2) (coe d_output_146 (coe v0))
                  (coe d_gp_148 (coe v0)) (coe d_gp'45'ok_150 (coe v0))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_out'45'ok_154 (coe v0)))
      C_Output_58
        -> coe
             (\ v2 ->
                coe
                  C_mkRegs_156 (coe d_input1_144 (coe v0)) (coe v2)
                  (coe d_gp_148 (coe v0)) (coe d_gp'45'ok_150 (coe v0))
                  (coe d_in1'45'ok_152 (coe v0))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      C_Gp_60 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkRegs_156 (coe d_input1_144 (coe v0))
                  (coe d_output_146 (coe v0))
                  (coe du_gp'45'upd_160 (coe v2) (coe v3) (coe d_gp_148 (coe v0)))
                  (coe
                     du_gp'45'upd_160 (coe v2)
                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                     (coe d_gp'45'ok_150 (coe v0)))
                  (coe d_in1'45'ok_152 (coe v0)) (coe d_out'45'ok_154 (coe v0)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.reg-ok
d_reg'45'ok_202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_AbstractReg_54 -> Bool
d_reg'45'ok_202 ~v0 v1 v2 = du_reg'45'ok_202 v1 v2
du_reg'45'ok_202 :: T_Registers_128 -> T_AbstractReg_54 -> Bool
du_reg'45'ok_202 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe d_in1'45'ok_152 (coe v0)
      C_Output_58 -> coe d_out'45'ok_154 (coe v0)
      C_Gp_60 v2 -> coe d_gp'45'ok_150 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.clear-gp
d_clear'45'gp_214 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_Registers_128
d_clear'45'gp_214 ~v0 v1 = du_clear'45'gp_214 v1
du_clear'45'gp_214 :: T_Registers_128 -> T_Registers_128
du_clear'45'gp_214 v0
  = coe
      C_mkRegs_156 (coe d_input1_144 (coe v0))
      (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe d_in1'45'ok_152 (coe v0)) (coe d_out'45'ok_154 (coe v0))
-- Once.CCC.Machine.SMCore.bit-after
d_bit'45'after_226 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool -> Bool -> Bool
d_bit'45'after_226 ~v0 ~v1 ~v2 v3 v4 v5
  = du_bit'45'after_226 v3 v4 v5
du_bit'45'after_226 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool -> Bool -> Bool
du_bit'45'after_226 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v1
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ans-word
d_ans'45'word_236 :: MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Bool
d_ans'45'word_236 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_Int_32
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_Float_34
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.sclob-ok
d_sclob'45'ok_248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Bool) -> Integer -> Bool
d_sclob'45'ok_248 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'sclob_146 (coe v0))
         (coe v2))
      (coe v1 v2)
-- Once.CCC.Machine.SMCore.sclob-le
d_sclob'45'le_262 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sclob'45'le_262 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Bool) ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_276 = erased
-- Once.CCC.Machine.SMCore.sigop-regs
d_sigop'45'regs_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Bool -> T_Registers_128 -> T_Registers_128
d_sigop'45'regs_286 v0 ~v1 v2 v3 v4 v5
  = du_sigop'45'regs_286 v0 v2 v3 v4 v5
du_sigop'45'regs_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Bool -> T_Registers_128 -> T_Registers_128
du_sigop'45'regs_286 v0 v1 v2 v3 v4
  = coe
      C_mkRegs_156 (coe d_input1_144 (coe v4))
      (coe d_output_146 (coe v4)) (coe d_gp_148 (coe v4))
      (coe d_sclob'45'ok_248 (coe v0) (coe d_gp'45'ok_150 (coe v4)))
      (coe
         du_bit'45'after_226
         (coe
            MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
            (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v2)))
         (coe d_in1'45'ok_152 (coe v4))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe
         du_bit'45'after_226
         (coe
            MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
            (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v2)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
            (coe d_ans'45'word_236 (coe v1)) (coe v3))
         (coe d_ans'45'word_236 (coe v1)))
-- Once.CCC.Machine.SMCore.sigop-regs-int
d_sigop'45'regs'45'int_310 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'regs'45'int_310 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_330 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  T_Registers_128 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_330 = erased
-- Once.CCC.Machine.SMCore.sigop-regs-read
d_sigop'45'regs'45'read_346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Bool ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'regs'45'read_346 = erased
-- Once.CCC.Machine.SMCore.mv-reg
d_mv'45'reg_370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 -> T_AbstractReg_54 -> T_Registers_128
d_mv'45'reg_370 ~v0 v1 v2 v3 = du_mv'45'reg_370 v1 v2 v3
du_mv'45'reg_370 ::
  T_Registers_128 ->
  T_AbstractReg_54 -> T_AbstractReg_54 -> T_Registers_128
du_mv'45'reg_370 v0 v1 v2
  = let v3
          = coe
              du_writeReg_184 v0 v2 (coe du_readReg_172 (coe v0) (coe v1)) in
    coe
      (case coe v1 of
         C_Input1_56
           -> case coe v2 of
                C_Output_58
                  -> coe
                       C_mkRegs_156 (coe d_input1_144 (coe v0))
                       (coe d_input1_144 (coe v0)) (coe d_gp_148 (coe v0))
                       (coe d_gp'45'ok_150 (coe v0)) (coe d_in1'45'ok_152 (coe v0))
                       (coe d_in1'45'ok_152 (coe v0))
                _ -> coe v3
         C_Output_58
           -> case coe v2 of
                C_Input1_56
                  -> coe
                       C_mkRegs_156 (coe d_output_146 (coe v0))
                       (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
                       (coe d_gp'45'ok_150 (coe v0)) (coe d_out'45'ok_154 (coe v0))
                       (coe d_out'45'ok_154 (coe v0))
                _ -> coe v3
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.mv-reg-read
d_mv'45'reg'45'read_392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mv'45'reg'45'read_392 = erased
-- Once.CCC.Machine.SMCore.drop-bit
d_drop'45'bit_440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_AbstractReg_54 -> T_Registers_128
d_drop'45'bit_440 ~v0 v1 v2 = du_drop'45'bit_440 v1 v2
du_drop'45'bit_440 ::
  T_Registers_128 -> T_AbstractReg_54 -> T_Registers_128
du_drop'45'bit_440 v0 v1
  = case coe v1 of
      C_Input1_56
        -> coe
             C_mkRegs_156 (coe d_input1_144 (coe v0))
             (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
             (coe d_gp'45'ok_150 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe d_out'45'ok_154 (coe v0))
      C_Output_58
        -> coe
             C_mkRegs_156 (coe d_input1_144 (coe v0))
             (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
             (coe d_gp'45'ok_150 (coe v0)) (coe d_in1'45'ok_152 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      C_Gp_60 v2
        -> coe
             C_mkRegs_156 (coe d_input1_144 (coe v0))
             (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
             (coe
                du_gp'45'upd_160 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                (coe d_gp'45'ok_150 (coe v0)))
             (coe d_in1'45'ok_152 (coe v0)) (coe d_out'45'ok_154 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.dropScratch
d_dropScratch_452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> T_Registers_128 -> T_Registers_128
d_dropScratch_452 ~v0 v1 v2 = du_dropScratch_452 v1 v2
du_dropScratch_452 ::
  T_AbstractReg_54 -> T_Registers_128 -> T_Registers_128
du_dropScratch_452 v0 v1
  = case coe v0 of
      C_Input1_56 -> coe du_drop'45'bit_440 (coe v1) (coe C_Output_58)
      C_Output_58 -> coe du_drop'45'bit_440 (coe v1) (coe C_Input1_56)
      C_Gp_60 v2
        -> coe
             du_drop'45'bit_440
             (coe du_drop'45'bit_440 (coe v1) (coe C_Input1_56))
             (coe C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.≡ᵇ-refl
d_'8801''7495''45'refl_464 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'refl_464 = erased
-- Once.CCC.Machine.SMCore.≡ᵇ-ne
d_'8801''7495''45'ne_472 ::
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'ne_472 = erased
-- Once.CCC.Machine.SMCore.gp-upd-same
d_gp'45'upd'45'same_500 ::
  () ->
  Integer ->
  AgdaAny ->
  (Integer -> AgdaAny) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'upd'45'same_500 = erased
-- Once.CCC.Machine.SMCore.gp-upd-other
d_gp'45'upd'45'other_520 ::
  () ->
  Integer ->
  Integer ->
  AgdaAny ->
  (Integer -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'upd'45'other_520 = erased
-- Once.CCC.Machine.SMCore.writeReg-ok
d_writeReg'45'ok_550 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  (T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'ok_550 = erased
-- Once.CCC.Machine.SMCore.writeReg-preserves
d_writeReg'45'preserves_666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'preserves_666 = erased
-- Once.CCC.Machine.SMCore.writeReg-same
d_writeReg'45'same_740 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'same_740 = erased
-- Once.CCC.Machine.SMCore.writeReg-read
d_writeReg'45'read_766 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_writeReg'45'read_766 ~v0 ~v1 v2 v3 ~v4
  = du_writeReg'45'read_766 v2 v3
du_writeReg'45'read_766 ::
  T_AbstractReg_54 ->
  T_AbstractReg_54 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_writeReg'45'read_766 v0 v1
  = coe du_by_780 (coe d__'8799'R__120 (coe v1) (coe v0))
-- Once.CCC.Machine.SMCore._.by
d_by_780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_by_780 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_by_780 v5
du_by_780 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_by_780 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased)
             else coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ROpnd
d_ROpnd_784 = ()
data T_ROpnd_784
  = C_ro'45'reg_786 T_AbstractReg_54 |
    C_ro'45'at_788 T_AbstractReg_54 Integer | C_ro'45'lit_790 Integer
-- Once.CCC.Machine.SMCore.ropndLit
d_ropndLit_792 :: T_ROpnd_784 -> Maybe Integer
d_ropndLit_792 v0
  = case coe v0 of
      C_ro'45'reg_786 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_ro'45'at_788 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_ro'45'lit_790 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ropndLits
d_ropndLits_802 :: [T_ROpnd_784] -> Integer -> Maybe Integer
d_ropndLits_802 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe d_ropndLit_792 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe d_ropndLits_802 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ropnds-fit
d_ropnds'45'fit_816 :: Bool -> [T_ROpnd_784] -> Bool
d_ropnds'45'fit_816 v0 v1
  = if coe v0
      then coe v0
      else (case coe v1 of
              [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
              (:) v2 v3
                -> case coe v2 of
                     C_ro'45'reg_786 v4 -> coe d_ropnds'45'fit_816 (coe v0) (coe v3)
                     C_ro'45'at_788 v4 v5 -> coe v0
                     C_ro'45'lit_790 v4 -> coe v0
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.Cond
d_Cond_834 = ()
data T_Cond_834
  = C_cd'45'tag_836 T_AbstractReg_54 |
    C_cd'45'cmp_838 MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
                    T_AbstractReg_54 T_ROpnd_784 |
    C_cd'45'zf_840 T_AbstractReg_54 |
    C_cd'45'mem_842 T_AbstractReg_54 Integer
-- Once.CCC.Machine.SMCore.RegOp
d_RegOp_844 = ()
data T_RegOp_844
  = C_out'45'nz_846 | C_out'45'z_848 |
    C_r'45'dead_850 T_AbstractReg_54 |
    C_r'45'sigop_856 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                     MAlonzo.Code.Once.Spec.Type.T_Ty_8
                     MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 [T_ROpnd_784]
                     T_AbstractReg_54
-- Once.CCC.Machine.SMCore.ListOp
d_ListOp_858 = ()
data T_ListOp_858
  = C_l'45'take_860 T_AbstractReg_54 Integer |
    C_l'45'give_862 T_AbstractReg_54 Integer |
    C_l'45'bump_864 T_AbstractReg_54 Integer |
    C_l'45'bumpt_866 T_AbstractReg_54 Integer | C_l'45'fits_868 |
    C_l'45'room_870 Integer
-- Once.CCC.Machine.SMCore.RegOps
d_RegOps_872 = ()
data T_RegOps_872
  = C_constructor_934 (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool)
                      (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
                       (Integer -> Maybe Integer) -> Bool)
                      Bool Bool Bool Bool Integer Integer
                      (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
                       (Integer -> Maybe Integer) -> Bool)
-- Once.CCC.Machine.SMCore.RegOps.inline
d_inline_908 ::
  T_RegOps_872 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline_908 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.inlineL
d_inlineL_914 ::
  T_RegOps_872 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_inlineL_914 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.mem-opnd
d_mem'45'opnd_916 :: T_RegOps_872 -> Bool
d_mem'45'opnd_916 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.imm-opnd
d_imm'45'opnd_918 :: T_RegOps_872 -> Bool
d_imm'45'opnd_918 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.alloc-any
d_alloc'45'any_920 :: T_RegOps_872 -> Bool
d_alloc'45'any_920 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.one-list
d_one'45'list_922 :: T_RegOps_872 -> Bool
d_one'45'list_922 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.align-1
d_align'45'1_924 :: T_RegOps_872 -> Integer
d_align'45'1_924 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.sig-clob
d_sig'45'clob_926 :: T_RegOps_872 -> Integer
d_sig'45'clob_926 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.rkill
d_rkill_932 ::
  T_RegOps_872 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_rkill_932 v0
  = case coe v0 of
      C_constructor_934 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.sv-nz
d_sv'45'nz_938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_StoredValue_64
d_sv'45'nz_938 ~v0 v1 = du_sv'45'nz_938 v1
du_sv'45'nz_938 :: T_StoredValue_64 -> T_StoredValue_64
du_sv'45'nz_938 v0
  = case coe v0 of
      C_SV'45'Ptr_68 v1 -> coe C_SV'45'Tag_70 (coe (1 :: Integer))
      C_SV'45'Tag_70 v1
        -> coe
             C_SV'45'Tag_70
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v1) (coe (0 :: Integer))) (coe (0 :: Integer))
                (coe (1 :: Integer)))
      C_SV'45'Lit_74 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    C_SV'45'Tag_70
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v3) (coe (0 :: Integer))) (coe (0 :: Integer))
                       (coe (1 :: Integer)))
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe C_SV'45'Tag_70 (coe (1 :: Integer))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v1 -> coe C_SV'45'Tag_70 (coe (1 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.sv-z
d_sv'45'z_946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_StoredValue_64
d_sv'45'z_946 ~v0 v1 = du_sv'45'z_946 v1
du_sv'45'z_946 :: T_StoredValue_64 -> T_StoredValue_64
du_sv'45'z_946 v0
  = case coe v0 of
      C_SV'45'Ptr_68 v1 -> coe C_SV'45'Tag_70 (coe (0 :: Integer))
      C_SV'45'Tag_70 v1
        -> coe
             C_SV'45'Tag_70
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v1) (coe (0 :: Integer))) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      C_SV'45'Lit_74 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    C_SV'45'Tag_70
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v3) (coe (0 :: Integer))) (coe (1 :: Integer))
                       (coe (0 :: Integer)))
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe C_SV'45'Tag_70 (coe (0 :: Integer))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v1 -> coe C_SV'45'Tag_70 (coe (0 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.sv-word
d_sv'45'word_954 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Bool
d_sv'45'word_954 v0 v1
  = case coe v1 of
      C_SV'45'Ptr_68 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_SV'45'Tag_70 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_SV'45'Lit_74 v2 v3 v4
        -> case coe v3 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    ltInt (coe v4)
                    (coe
                       MAlonzo.Code.Data.Nat.Base.d__'94'__276 (coe (2 :: Integer))
                       (coe
                          MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                             (coe v0))))
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.nz-gate
d_nz'45'gate_962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> Bool
d_nz'45'gate_962 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_out'45'ok_154 (coe v1))
      (coe d_sv'45'word_954 (coe v0) (coe d_output_146 (coe v1)))
-- Once.CCC.Machine.SMCore.nz-out
d_nz'45'out_970 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'out_970 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_984 = erased
-- Once.CCC.Machine.SMCore.nz-sv
d_nz'45'sv_990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'sv_990 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_1004 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1004 = erased
-- Once.CCC.Machine.SMCore.nz-both
d_nz'45'both_1012 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'both_1012 = erased
-- Once.CCC.Machine.SMCore.bit-word
d_bit'45'word_1018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bit'45'word_1018 = erased
-- Once.CCC.Machine.SMCore._.pos
d_pos_1028 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pos_1028 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_1038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1038 = erased
-- Once.CCC.Machine.SMCore.LocState
d_LocState_1042 a0 = ()
data T_LocState_1042
  = C_mkLocState_1078 T_Registers_128
                      (AgdaAny -> Integer -> Maybe T_StoredValue_64)
                      (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
                       Maybe T_StoredValue_64)
                      Bool [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58] Bool
                      Bool (Integer -> Bool)
-- Once.CCC.Machine.SMCore.LocState.regs
d_regs_1062 :: T_LocState_1042 -> T_Registers_128
d_regs_1062 v0
  = case coe v0 of
      C_mkLocState_1078 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.stackMem
d_stackMem_1064 ::
  T_LocState_1042 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_stackMem_1064 v0
  = case coe v0 of
      C_mkLocState_1078 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.heapMem
d_heapMem_1066 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_heapMem_1066 v0
  = case coe v0 of
      C_mkLocState_1078 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.halted
d_halted_1068 :: T_LocState_1042 -> Bool
d_halted_1068 v0
  = case coe v0 of
      C_mkLocState_1078 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.ev-log
d_ev'45'log_1070 ::
  T_LocState_1042 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_ev'45'log_1070 v0
  = case coe v0 of
      C_mkLocState_1078 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.left
d_left_1072 :: T_LocState_1042 -> Bool
d_left_1072 v0
  = case coe v0 of
      C_mkLocState_1078 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.faulted
d_faulted_1074 :: T_LocState_1042 -> Bool
d_faulted_1074 v0
  = case coe v0 of
      C_mkLocState_1078 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.rdead
d_rdead_1076 :: T_LocState_1042 -> Integer -> Bool
d_rdead_1076 v0
  = case coe v0 of
      C_mkLocState_1078 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ending
d_ending_1082 ::
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ending_1082 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe d_left_1072 (coe v0)) (coe d_faulted_1074 (coe v0))
-- Once.CCC.Machine.SMCore.decodeWs
d_decodeWs_1090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  [T_StoredValue_64] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decodeWs_1090 ~v0 v1 v2 v3 = du_decodeWs_1090 v1 v2 v3
du_decodeWs_1090 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  [T_StoredValue_64] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decodeWs_1090 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v2))
         MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
           -> case coe v2 of
                (:) v4 v5
                  -> case coe v4 of
                       C_SV'45'Lit_74 v6 v7 v8
                         -> case coe v7 of
                              MAlonzo.Code.Once.Type.C_fits'45'int_26
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                                        (coe v5))
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
           -> case coe v2 of
                (:) v4 v5
                  -> case coe v4 of
                       C_SV'45'Lit_74 v6 v7 v8
                         -> case coe v7 of
                              MAlonzo.Code.Once.Type.C_fits'45'float_28
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                                        (coe v5))
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v6 v7
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v8 v9
                  -> coe
                       du_decPair_1098 (coe du_decodeWs_1090 (coe v9) (coe v7))
                       (coe du_decodeWs_1090 (coe v8) (coe v6) (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.decPair
d_decPair_1098 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  ([T_StoredValue_64] ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decPair_1098 ~v0 ~v1 ~v2 v3 v4 = du_decPair_1098 v3 v4
du_decPair_1098 ::
  ([T_StoredValue_64] ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decPair_1098 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe du_decPair2_1106 (coe v3) (coe v0 v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.decPair2
d_decPair2_1106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decPair2_1106 ~v0 ~v1 ~v2 v3 v4 = du_decPair2_1106 v3 v4
du_decPair2_1106 ::
  AgdaAny ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decPair2_1106 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v3))
                       (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.rSigopRes
d_rSigopRes_1146 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
d_rSigopRes_1146 ~v0 v1 v2 v3 = du_rSigopRes_1146 v1 v2 v3
du_rSigopRes_1146 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
du_rSigopRes_1146 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe
             C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
             (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
      MAlonzo.Code.Once.Res.C_returns_12 v3
        -> coe C_SV'45'Lit_74 (coe v0) (coe v1) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.rSigopVal
d_rSigopVal_1160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_StoredValue_64
d_rSigopVal_1160 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
              (coe MAlonzo.Code.Once.Type.C_fits'45'int_26)
              (coe (0 :: Integer)) in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> case coe v5 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                  -> case coe v6 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
                         -> case coe v9 of
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                                -> coe
                                     du_rSigopRes_1146 (coe v2) (coe v8)
                                     (coe
                                        MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_226
                                           (coe v0))
                                        v3
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                                           (coe v0))
                                        v10)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v7
                _ -> coe v7
         _ -> coe v7)
-- Once.CCC.Machine.SMCore.atWord
d_atWord_1180 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  Integer -> T_StoredValue_64 -> Maybe T_StoredValue_64
d_atWord_1180 ~v0 v1 v2 v3 = du_atWord_1180 v1 v2 v3
du_atWord_1180 ::
  T_LocState_1042 ->
  Integer -> T_StoredValue_64 -> Maybe T_StoredValue_64
du_atWord_1180 v0 v1 v2
  = case coe v2 of
      C_SV'45'Ptr_68 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
               -> coe d_stackMem_1064 v0 v4 (addInt (coe v1) (coe v5))
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
               -> coe
                    d_heapMem_1066 v0
                    (MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90
                       (coe v4) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Tag_70 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Lit_74 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Code_76 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.regIn
d_regIn_1208 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> Bool
d_regIn_1208 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Output_58 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Gp_60 v2
        -> coe
             ltInt (coe v2)
             (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'gp_144 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.regRd
d_regRd_1220 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 -> T_AbstractReg_54 -> Bool
d_regRd_1220 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_regIn_1208 (coe v0) (coe v2))
      (coe du_reg'45'ok_202 (coe d_regs_1062 (coe v1)) (coe v2))
-- Once.CCC.Machine.SMCore.ifRd
d_ifRd_1230 :: () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
d_ifRd_1230 ~v0 v1 v2 = du_ifRd_1230 v1 v2
du_ifRd_1230 :: Bool -> Maybe AgdaAny -> Maybe AgdaAny
du_ifRd_1230 v0 v1
  = if coe v0
      then coe v1
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.CCC.Machine.SMCore.opndWord
d_opndWord_1238 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 -> T_ROpnd_784 -> Maybe T_StoredValue_64
d_opndWord_1238 v0 v1 v2
  = case coe v2 of
      C_ro'45'reg_786 v3
        -> coe
             du_ifRd_1230 (coe d_regRd_1220 (coe v0) (coe v1) (coe v3))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe du_readReg_172 (coe d_regs_1062 (coe v1)) (coe v3)))
      C_ro'45'at_788 v3 v4
        -> coe
             du_ifRd_1230 (coe d_regRd_1220 (coe v0) (coe v1) (coe v3))
             (coe
                du_atWord_1180 (coe v1) (coe v4)
                (coe du_readReg_172 (coe d_regs_1062 (coe v1)) (coe v3)))
      C_ro'45'lit_790 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26)
                (coe
                   MAlonzo.Code.Once.IR.Semantics.Boundary.du_atTarget_62
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230 (coe v0))
                   (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.intOf
d_intOf_1258 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Maybe Integer
d_intOf_1258 ~v0 v1 = du_intOf_1258 v1
du_intOf_1258 :: T_StoredValue_64 -> Maybe Integer
du_intOf_1258 v0
  = case coe v0 of
      C_SV'45'Ptr_68 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Tag_70 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Lit_74 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.cmpTest
d_cmpTest_1264 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64 -> Maybe Bool
d_cmpTest_1264 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe
                      MAlonzo.Code.Once.Arith.CmpOp.d_cmp'45'word_22
                      (coe
                         MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14
                         (coe
                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                            (coe v0)))
                      (coe v1) (coe v4) (coe v5))))
           (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
           (coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (coe du_intOf_1258)
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v3))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (coe du_intOf_1258)
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v2)
-- Once.CCC.Machine.SMCore.zfTest
d_zfTest_1280 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 -> T_AbstractReg_54 -> Maybe Bool
d_zfTest_1280 v0 v1 v2
  = coe
      d_cmpTest_1264 (coe v0)
      (coe MAlonzo.Code.Once.Arith.CmpOp.C_c'45'eq_16)
      (coe
         d_opndWord_1238 (coe v0) (coe v1) (coe C_ro'45'reg_786 (coe v2)))
      (coe
         d_opndWord_1238 (coe v0) (coe v1)
         (coe C_ro'45'lit_790 (coe (0 :: Integer))))
-- Once.CCC.Machine.SMCore.consW
d_consW_1288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  Maybe [T_StoredValue_64] -> Maybe [T_StoredValue_64]
d_consW_1288 ~v0 v1 v2 = du_consW_1288 v1 v2
du_consW_1288 ::
  Maybe T_StoredValue_64 ->
  Maybe [T_StoredValue_64] -> Maybe [T_StoredValue_64]
du_consW_1288 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.opndWords
d_opndWords_1298 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 -> [T_ROpnd_784] -> Maybe [T_StoredValue_64]
d_opndWords_1298 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
      (:) v3 v4
        -> coe
             du_consW_1288 (coe d_opndWord_1238 (coe v0) (coe v1) (coe v3))
             (coe d_opndWords_1298 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.decodeM
d_decodeM_1312 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  Maybe [T_StoredValue_64] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decodeM_1312 ~v0 v1 v2 v3 = du_decodeM_1312 v1 v2 v3
du_decodeM_1312 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  Maybe [T_StoredValue_64] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decodeM_1312 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du_decodeWs_1090 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.rkill
d_rkill_1322 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> T_Registers_128 -> T_Registers_128
d_rkill_1322 ~v0 v1 v2 = du_rkill_1322 v1 v2
du_rkill_1322 :: Bool -> T_Registers_128 -> T_Registers_128
du_rkill_1322 v0 v1
  = coe
      C_mkRegs_156 (coe d_input1_144 (coe v1))
      (coe d_output_146 (coe v1)) (coe d_gp_148 (coe v1))
      (coe d_gp'45'ok_150 (coe v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe d_in1'45'ok_152 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe d_out'45'ok_154 (coe v1)))
-- Once.CCC.Machine.SMCore.rkill-read
d_rkill'45'read_1336 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rkill'45'read_1336 = erased
-- Once.CCC.Machine.SMCore.setReg
d_setReg_1354 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_RegOp_844 -> T_LocState_1042 -> T_Registers_128
d_setReg_1354 v0 v1 v2
  = case coe v1 of
      C_out'45'nz_846
        -> coe
             du_writeReg_184 (d_regs_1062 (coe v2)) (coe C_Output_58)
             (coe
                du_sv'45'nz_938
                (coe du_readReg_172 (coe d_regs_1062 (coe v2)) (coe C_Output_58)))
      C_out'45'z_848
        -> coe
             du_writeReg_184 (d_regs_1062 (coe v2)) (coe C_Output_58)
             (coe
                du_sv'45'z_946
                (coe du_readReg_172 (coe d_regs_1062 (coe v2)) (coe C_Output_58)))
      C_r'45'dead_850 v3
        -> coe du_dropScratch_452 (coe v3) (coe d_regs_1062 (coe v2))
      C_r'45'sigop_856 v3 v4 v5 v6 v7
        -> coe
             du_writeReg_184
             (coe
                du_rkill_1322
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rkill_158 v0 v3 v4 v5
                   (d_ropndLits_802 (coe v6)))
                (coe d_regs_1062 (coe v2)))
             v7
             (d_rSigopVal_1160
                (coe v0) (coe v3) (coe v4) (coe v5)
                (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v5))
                (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v4))
                (coe
                   du_decodeM_1312 (coe v3)
                   (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v5))
                   (coe d_opndWords_1298 (coe v0) (coe v2) (coe v6))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.exec-reg-op
d_exec'45'reg'45'op_1378 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_RegOp_844 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'reg'45'op_1378 v0 v1 v2
  = coe
      C_mkLocState_1078 (coe d_setReg_1354 (coe v0) (coe v1) (coe v2))
      (coe d_stackMem_1064 (coe v2)) (coe d_heapMem_1066 (coe v2))
      (coe d_halted_1068 (coe v2)) (coe d_ev'45'log_1070 (coe v2))
      (coe d_left_1072 (coe v2)) (coe d_faulted_1074 (coe v2))
      (coe d_rdead_1076 (coe v2))
-- Once.CCC.Machine.SMCore.AllocMode
d_AllocMode_1384 = ()
data T_AllocMode_1384 = C_Stack_1386 | C_Heap_1388
-- Once.CCC.Machine.SMCore.size-with-aux
d_size'45'with'45'aux_1396 ::
  Integer ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
d_size'45'with'45'aux_1396 v0 v1 ~v2 v3 v4
  = du_size'45'with'45'aux_1396 v0 v1 v3 v4
du_size'45'with'45'aux_1396 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
du_size'45'with'45'aux_1396 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then coe seq (coe v5) (coe v0)
             else coe seq (coe v5) (coe v2 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.size-with
d_size'45'with_1412 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
d_size'45'with_1412 v0 v1 v2 v3
  = coe
      du_size'45'with'45'aux_1396 (coe v0) (coe v3) (coe v2)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v1))
-- Once.CCC.Machine.SMCore.AllocState
d_AllocState_1424 a0 = ()
data T_AllocState_1424
  = C_mkAllocState_1568 AgdaAny
                        [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] Integer Integer Integer
                        (Integer -> Integer) (Integer -> Bool)
-- Once.CCC.Machine.SMCore.AllocState.current-frame
d_current'45'frame_1554 :: T_AllocState_1424 -> AgdaAny
d_current'45'frame_1554 v0
  = case coe v0 of
      C_mkAllocState_1568 v1 v2 v3 v4 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.saved-frames
d_saved'45'frames_1556 ::
  T_AllocState_1424 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_saved'45'frames_1556 v0
  = case coe v0 of
      C_mkAllocState_1568 v1 v2 v3 v4 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.frame-slots
d_frame'45'slots_1558 :: T_AllocState_1424 -> Integer
d_frame'45'slots_1558 v0
  = case coe v0 of
      C_mkAllocState_1568 v1 v2 v3 v4 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.next-slot
d_next'45'slot_1560 :: T_AllocState_1424 -> Integer
d_next'45'slot_1560 v0
  = case coe v0 of
      C_mkAllocState_1568 v1 v2 v3 v4 v5 v6 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.next-heap-ref
d_next'45'heap'45'ref_1562 :: T_AllocState_1424 -> Integer
d_next'45'heap'45'ref_1562 v0
  = case coe v0 of
      C_mkAllocState_1568 v1 v2 v3 v4 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.block-size
d_block'45'size_1564 :: T_AllocState_1424 -> Integer -> Integer
d_block'45'size_1564 v0
  = case coe v0 of
      C_mkAllocState_1568 v1 v2 v3 v4 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.freed
d_freed_1566 :: T_AllocState_1424 -> Integer -> Bool
d_freed_1566 v0
  = case coe v0 of
      C_mkAllocState_1568 v1 v2 v3 v4 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.readStackLoc
d_readStackLoc_1630 ::
  T_LocState_1042 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_1630 v0 v1 v2 = coe d_stackMem_1064 v0 v1 v2
-- Once.CCC.Machine.SMCore.MemOps.readHeapLoc
d_readHeapLoc_1638 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_1638 v0 v1 = coe d_heapMem_1066 v0 v1
-- Once.CCC.Machine.SMCore.MemOps.readLoc
d_readLoc_1644 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_1644 ~v0 v1 v2 = du_readLoc_1644 v1 v2
du_readLoc_1644 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_1644 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe d_stackMem_1064 v0 v2 v3
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe d_heapMem_1066 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeStackMem-aux
d_writeStackMem'45'aux_1664 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_1664 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_writeStackMem'45'aux_1664 v5 v6 v7 v8
du_writeStackMem'45'aux_1664 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_1664 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then coe
                    seq (coe v5)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v6 v7
                         -> if coe v6
                              then coe
                                     seq (coe v7)
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
                              else coe seq (coe v7) (coe v2)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             else coe seq (coe v5) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeStackMem
d_writeStackMem_1672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_1672 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_writeStackMem'45'aux_1664
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__118 v0 v2 v5)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v6))
      (coe v1 v5 v6) (coe v4)
-- Once.CCC.Machine.SMCore.MemOps.clear-frame-aux
d_clear'45'frame'45'aux_1694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_1694 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_clear'45'frame'45'aux_1694 v5 v6 v7
du_clear'45'frame'45'aux_1694 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_1694 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v5 v6
                         -> if coe v5
                              then coe
                                     seq (coe v6) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              else coe seq (coe v6) (coe v2)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             else coe seq (coe v4) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.clear-frame
d_clear'45'frame_1700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_1700 v0 v1 v2 v3 v4 v5
  = coe
      du_clear'45'frame'45'aux_1694
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__118 v0 v2 v4)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'60''63'__3172 (coe v5)
         (coe v3))
      (coe v1 v4 v5)
-- Once.CCC.Machine.SMCore.MemOps.clear-frame-just
d_clear'45'frame'45'just_1724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_1724 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeHeapMem-aux
d_writeHeapMem'45'aux_1776 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_1776 ~v0 ~v1 ~v2 v3 v4 v5
  = du_writeHeapMem'45'aux_1776 v3 v4 v5
du_writeHeapMem'45'aux_1776 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_1776 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             else coe seq (coe v4) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeHeapMem
d_writeHeapMem_1782 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_1782 ~v0 v1 v2 v3 v4
  = du_writeHeapMem_1782 v1 v2 v3 v4
du_writeHeapMem_1782 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_1782 v0 v1 v2 v3
  = coe
      du_writeHeapMem'45'aux_1776
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d__'8799'HL__72 (coe v1)
         (coe v3))
      (coe v0 v3) (coe v2)
-- Once.CCC.Machine.SMCore.MemOps.forgetHeapMem-aux
d_forgetHeapMem'45'aux_1796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_1796 ~v0 ~v1 ~v2 v3 v4
  = du_forgetHeapMem'45'aux_1796 v3 v4
du_forgetHeapMem'45'aux_1796 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_1796 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             else coe seq (coe v3) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.forgetHeapMem
d_forgetHeapMem_1800 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_1800 ~v0 v1 v2 v3 = du_forgetHeapMem_1800 v1 v2 v3
du_forgetHeapMem_1800 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_1800 v0 v1 v2
  = coe
      du_forgetHeapMem'45'aux_1796
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d__'8799'HL__72 (coe v1)
         (coe v2))
      (coe v0 v2)
-- Once.CCC.Machine.SMCore.MemOps.clearBlock-aux
d_clearBlock'45'aux_1812 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_1812 ~v0 ~v1 ~v2 v3 v4
  = du_clearBlock'45'aux_1812 v3 v4
du_clearBlock'45'aux_1812 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_1812 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             else coe seq (coe v3) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.clearBlock
d_clearBlock_1816 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_1816 ~v0 v1 v2 v3 = du_clearBlock_1816 v1 v2 v3
du_clearBlock_1816 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_1816 v0 v1 v2
  = coe
      du_clearBlock'45'aux_1812
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
         (coe
            MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
            (coe
               MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v2)))
         (coe v1))
      (coe v0 v2)
-- Once.CCC.Machine.SMCore.MemOps.writeLocToStack
d_writeLocToStack_1824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_1042
d_writeLocToStack_1824 v0 v1 v2 v3 v4
  = coe
      C_mkLocState_1078 (coe d_regs_1062 (coe v1))
      (coe
         d_writeStackMem_1672 (coe v0) (coe d_stackMem_1064 (coe v1))
         (coe v2) (coe v3) (coe v4))
      (coe d_heapMem_1066 (coe v1)) (coe d_halted_1068 (coe v1))
      (coe d_ev'45'log_1070 (coe v1)) (coe d_left_1072 (coe v1))
      (coe d_faulted_1074 (coe v1)) (coe d_rdead_1076 (coe v1))
-- Once.CCC.Machine.SMCore.MemOps.writeLocToHeap
d_writeLocToHeap_1834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1042
d_writeLocToHeap_1834 ~v0 v1 v2 v3
  = du_writeLocToHeap_1834 v1 v2 v3
du_writeLocToHeap_1834 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1042
du_writeLocToHeap_1834 v0 v1 v2
  = coe
      C_mkLocState_1078 (coe d_regs_1062 (coe v0))
      (coe d_stackMem_1064 (coe v0))
      (coe
         du_writeHeapMem_1782 (coe d_heapMem_1066 (coe v0)) (coe v1)
         (coe v2))
      (coe d_halted_1068 (coe v0)) (coe d_ev'45'log_1070 (coe v0))
      (coe d_left_1072 (coe v0)) (coe d_faulted_1074 (coe v0))
      (coe d_rdead_1076 (coe v0))
-- Once.CCC.Machine.SMCore.MemOps.writeLoc
d_writeLoc_1842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042
d_writeLoc_1842 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
        -> coe
             d_writeLocToStack_1824 (coe v0) (coe v1) (coe v4) (coe v5) (coe v3)
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
        -> case coe v3 of
             C_SV'45'Ptr_68 v5
               -> coe
                    seq (coe v5)
                    (coe du_writeLocToHeap_1834 (coe v1) (coe v4) (coe v3))
             C_SV'45'Tag_70 v5
               -> coe du_writeLocToHeap_1834 (coe v1) (coe v4) (coe v3)
             C_SV'45'Lit_74 v5 v6 v7
               -> coe du_writeLocToHeap_1834 (coe v1) (coe v4) (coe v3)
             C_SV'45'Code_76 v5
               -> coe du_writeLocToHeap_1834 (coe v1) (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-regs
d_writeLoc'45'regs_1892 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_1892 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-halted
d_writeLoc'45'halted_1930 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_1930 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_1970 ::
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_1970 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_1990 ::
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_1990 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_1042 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2018 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2050 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2328 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2328 = erased
-- Once.CCC.Machine.SMCore.LocSourceExt
d_LocSourceExt_2380 a0 = ()
data T_LocSourceExt_2380
  = C_Loc_2384 MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 |
    C_IndReg_2386 T_AbstractReg_54 | C_IndRegSuc_2388 T_AbstractReg_54
-- Once.CCC.Machine.SMCore.sv-as-loc
d_sv'45'as'45'loc_2392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_sv'45'as'45'loc_2392 ~v0 v1 = du_sv'45'as'45'loc_2392 v1
du_sv'45'as'45'loc_2392 ::
  T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_sv'45'as'45'loc_2392 v0
  = case coe v0 of
      C_SV'45'Ptr_68 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      C_SV'45'Tag_70 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Lit_74 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Code_76 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.resolveSourceExt
d_resolveSourceExt_2398 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_LocSourceExt_2380 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_resolveSourceExt_2398 ~v0 v1 v2 = du_resolveSourceExt_2398 v1 v2
du_resolveSourceExt_2398 ::
  T_Registers_128 ->
  T_LocSourceExt_2380 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_resolveSourceExt_2398 v0 v1
  = case coe v1 of
      C_Loc_2384 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
      C_IndReg_2386 v2
        -> coe
             du_sv'45'as'45'loc_2392 (coe du_readReg_172 (coe v0) (coe v2))
      C_IndRegSuc_2388 v2
        -> let v3
                 = coe
                     du_sv'45'as'45'loc_2392 (coe du_readReg_172 (coe v0) (coe v2)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe du_sucLoc_80 (coe v4))
                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Instr
d_Instr_2428 a0 = ()
data T_Instr_2428
  = C_load_2432 T_AbstractReg_54 T_LocSourceExt_2380 |
    C_store_2434 T_LocSourceExt_2380 T_AbstractReg_54 |
    C_mov_2436 T_AbstractReg_54 T_AbstractReg_54
-- Once.CCC.Machine.SMCore.win-pick
d_win'45'pick_2440 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool -> Bool
d_win'45'pick_2440 ~v0 v1 v2 v3 = du_win'45'pick_2440 v1 v2 v3
du_win'45'pick_2440 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool -> Bool
du_win'45'pick_2440 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe MAlonzo.Code.Data.Bool.Base.d__'8744'__30 (coe v1) (coe v2))
             else coe seq (coe v4) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame
d_clear'45'frame_2456 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_2456 v0 = coe d_clear'45'frame_1700 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame-aux
d_clear'45'frame'45'aux_2458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_2458 ~v0 = du_clear'45'frame'45'aux_2458
du_clear'45'frame'45'aux_2458 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_2458 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1694 v4 v5 v6
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame-just
d_clear'45'frame'45'just_2460 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_2460 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.clearBlock
d_clearBlock_2462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_2462 ~v0 = du_clearBlock_2462
du_clearBlock_2462 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_2462 = coe du_clearBlock_1816
-- Once.CCC.Machine.SMCore.ExecFinal._.clearBlock-aux
d_clearBlock'45'aux_2464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_2464 ~v0 = du_clearBlock'45'aux_2464
du_clearBlock'45'aux_2464 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_2464 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1812 v2 v3
-- Once.CCC.Machine.SMCore.ExecFinal._.forgetHeapMem
d_forgetHeapMem_2466 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_2466 ~v0 = du_forgetHeapMem_2466
du_forgetHeapMem_2466 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_2466 = coe du_forgetHeapMem_1800
-- Once.CCC.Machine.SMCore.ExecFinal._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_2468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_2468 ~v0 = du_forgetHeapMem'45'aux_2468
du_forgetHeapMem'45'aux_2468 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_2468 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1796 v2 v3
-- Once.CCC.Machine.SMCore.ExecFinal._.readHeapLoc
d_readHeapLoc_2470 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_2470 v0 v1 = coe d_heapMem_1066 v0 v1
-- Once.CCC.Machine.SMCore.ExecFinal._.readLoc
d_readLoc_2472 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_2472 ~v0 = du_readLoc_2472
du_readLoc_2472 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_2472 = coe du_readLoc_1644
-- Once.CCC.Machine.SMCore.ExecFinal._.readStackLoc
d_readStackLoc_2474 ::
  T_LocState_1042 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_2474 v0 v1 v2 = coe d_stackMem_1064 v0 v1 v2
-- Once.CCC.Machine.SMCore.ExecFinal._.writeHeapMem
d_writeHeapMem_2476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_2476 ~v0 = du_writeHeapMem_2476
du_writeHeapMem_2476 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_2476 = coe du_writeHeapMem_1782
-- Once.CCC.Machine.SMCore.ExecFinal._.writeHeapMem-aux
d_writeHeapMem'45'aux_2478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_2478 ~v0 = du_writeHeapMem'45'aux_2478
du_writeHeapMem'45'aux_2478 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_2478 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1776 v2 v3 v4
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc
d_writeLoc_2480 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042
d_writeLoc_2480 v0 = coe d_writeLoc_1842 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-halted
d_writeLoc'45'halted_2482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_2482 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_2484 ::
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_2484 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2486 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_1042 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2488 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2490 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2490 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-regs
d_writeLoc'45'regs_2492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_2492 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_2494 ::
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_2494 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLocToHeap
d_writeLocToHeap_2496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1042
d_writeLocToHeap_2496 ~v0 = du_writeLocToHeap_2496
du_writeLocToHeap_2496 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1042
du_writeLocToHeap_2496 = coe du_writeLocToHeap_1834
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLocToStack
d_writeLocToStack_2498 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_1042
d_writeLocToStack_2498 v0 = coe d_writeLocToStack_1824 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeStackMem
d_writeStackMem_2500 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_2500 v0 = coe d_writeStackMem_1672 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeStackMem-aux
d_writeStackMem'45'aux_2502 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_2502 ~v0 = du_writeStackMem'45'aux_2502
du_writeStackMem'45'aux_2502 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_2502 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1664 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-with-value
d_exec'45'load'45'with'45'value_2504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'with'45'value_2504 ~v0 v1 v2
  = du_exec'45'load'45'with'45'value_2504 v1 v2
du_exec'45'load'45'with'45'value_2504 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'with'45'value_2504 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_1078
                  (coe du_writeReg_184 (d_regs_1062 (coe v3)) v0 v2)
                  (coe d_stackMem_1064 (coe v3)) (coe d_heapMem_1066 (coe v3))
                  (coe d_halted_1068 (coe v3)) (coe d_ev'45'log_1070 (coe v3))
                  (coe d_left_1072 (coe v3)) (coe d_faulted_1074 (coe v3))
                  (coe d_rdead_1076 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v2))
                  (coe d_stackMem_1064 (coe v2)) (coe d_heapMem_1066 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v2)) (coe d_left_1072 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_2516 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'via'45'resolved_2516 ~v0 v1 v2
  = du_exec'45'load'45'via'45'resolved_2516 v1 v2
du_exec'45'load'45'via'45'resolved_2516 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'via'45'resolved_2516 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  du_exec'45'load'45'with'45'value_2504 v0
                  (coe du_readLoc_1644 (coe v3) (coe v2)) v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v2))
                  (coe d_stackMem_1064 (coe v2)) (coe d_heapMem_1066 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v2)) (coe d_left_1072 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-load-value
d_rec'45'load'45'value_2528 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1042 -> T_LocState_1042
d_rec'45'load'45'value_2528 ~v0 v1 v2
  = du_rec'45'load'45'value_2528 v1 v2
du_rec'45'load'45'value_2528 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1042 -> T_LocState_1042
du_rec'45'load'45'value_2528 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 ->
                coe
                  C_mkLocState_1078
                  (coe du_writeReg_184 (d_regs_1062 (coe v4)) v0 v2)
                  (coe d_stackMem_1064 (coe v4)) (coe d_heapMem_1066 (coe v4))
                  (coe d_halted_1068 (coe v4)) (coe d_ev'45'log_1070 (coe v4))
                  (coe d_left_1072 (coe v4)) (coe d_faulted_1074 (coe v4))
                  (coe d_rdead_1076 (coe v4)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                if coe v2
                  then coe
                         (\ v3 ->
                            coe
                              C_mkLocState_1078
                              (coe du_drop'45'bit_440 (coe d_regs_1062 (coe v3)) (coe v0))
                              (coe d_stackMem_1064 (coe v3)) (coe d_heapMem_1066 (coe v3))
                              (coe d_halted_1068 (coe v3)) (coe d_ev'45'log_1070 (coe v3))
                              (coe d_left_1072 (coe v3)) (coe d_faulted_1074 (coe v3))
                              (coe d_rdead_1076 (coe v3)))
                  else coe
                         (\ v3 ->
                            coe
                              C_mkLocState_1078 (coe d_regs_1062 (coe v3))
                              (coe d_stackMem_1064 (coe v3)) (coe d_heapMem_1066 (coe v3))
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                              (coe d_ev'45'log_1070 (coe v3)) (coe d_left_1072 (coe v3))
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                              (coe d_rdead_1076 (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-load
d_rec'45'load_2546 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_rec'45'load_2546 ~v0 v1 v2 v3 = du_rec'45'load_2546 v1 v2 v3
du_rec'45'load_2546 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_rec'45'load_2546 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             (\ v4 ->
                coe
                  du_rec'45'load'45'value_2528 v0
                  (coe du_readLoc_1644 (coe v4) (coe v3)) (coe d_rdead_1076 v4 v1)
                  v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v3))
                  (coe d_stackMem_1064 (coe v3)) (coe d_heapMem_1066 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v3)) (coe d_left_1072 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-forget
d_rec'45'forget_2562 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_rec'45'forget_2562 ~v0 v1 v2 = du_rec'45'forget_2562 v1 v2
du_rec'45'forget_2562 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_rec'45'forget_2562 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v3 v4
               -> coe
                    (\ v5 ->
                       coe
                         C_mkLocState_1078 (coe d_regs_1062 (coe v5))
                         (coe d_stackMem_1064 (coe v5)) (coe d_heapMem_1066 (coe v5))
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                         (coe d_ev'45'log_1070 (coe v5)) (coe d_left_1072 (coe v5))
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                         (coe d_rdead_1076 (coe v5)))
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v3
               -> coe
                    (\ v4 ->
                       coe
                         C_mkLocState_1078 (coe d_regs_1062 (coe v4))
                         (coe d_stackMem_1064 (coe v4))
                         (coe du_forgetHeapMem_1800 (coe d_heapMem_1066 (coe v4)) (coe v3))
                         (coe d_halted_1068 (coe v4)) (coe d_ev'45'log_1070 (coe v4))
                         (coe d_left_1072 (coe v4)) (coe d_faulted_1074 (coe v4))
                         (coe
                            du_gp'45'upd_160 (coe v0)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                            (coe d_rdead_1076 (coe v4))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v2))
                  (coe d_stackMem_1064 (coe v2)) (coe d_heapMem_1066 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v2)) (coe d_left_1072 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_2578 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'via'45'resolved_2578 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 -> d_writeLoc_1842 (coe v0) (coe v4) (coe v2) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v3))
                  (coe d_stackMem_1064 (coe v3)) (coe d_heapMem_1066 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v3)) (coe d_left_1072 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-store
d_rec'45'store_2588 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_rec'45'store_2588 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v3)
      (coe d_exec'45'store'45'via'45'resolved_2578 v0 v2 v4 v5)
      (coe du_rec'45'forget_2562 v1 v2 v5)
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_2600 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'at'45'resolved_2600 ~v0 v1 v2 v3
  = du_exec'45'load'45'at'45'resolved_2600 v1 v2 v3
du_exec'45'load'45'at'45'resolved_2600 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'at'45'resolved_2600 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             (\ v4 ->
                coe
                  du_exec'45'load'45'with'45'value_2504 v1
                  (coe
                     du_readLoc_1644 (coe v4) (coe du_offsetLoc_90 (coe v3) (coe v0)))
                  v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v3))
                  (coe d_stackMem_1064 (coe v3)) (coe d_heapMem_1066 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v3)) (coe d_left_1072 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.in-block?
d_in'45'block'63'_2616 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_2616 ~v0 v1 v2 = du_in'45'block'63'_2616 v1 v2
du_in'45'block'63'_2616 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_2616 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe
             ltInt
             (coe
                MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'offset_46 (coe v2))
             (coe
                v0
                (MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                   (coe
                      MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-in-block
d_exec'45'store'45'in'45'block_2624 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'in'45'block_2624 v0 v1
  = if coe v1
      then coe
             (\ v2 v3 v4 -> d_writeLoc_1842 (coe v0) (coe v4) (coe v2) (coe v3))
      else coe
             (\ v2 v3 v4 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v4))
                  (coe d_stackMem_1064 (coe v4)) (coe d_heapMem_1066 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v4)) (coe d_left_1072 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v4)))
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_2634 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'at'45'resolved_2634 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             (\ v5 v6 ->
                coe
                  d_exec'45'store'45'in'45'block_2624 v0
                  (coe
                     du_in'45'block'63'_2616 (coe v1)
                     (coe du_offsetLoc_90 (coe v4) (coe v2)))
                  (coe du_offsetLoc_90 (coe v4) (coe v2)) v5 v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v4 v5 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v5))
                  (coe d_stackMem_1064 (coe v5)) (coe d_heapMem_1066 (coe v5))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v5)) (coe d_left_1072 (coe v5))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-addr-in-block
d_exec'45'addr'45'in'45'block_2652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'addr'45'in'45'block_2652 ~v0 v1 v2
  = du_exec'45'addr'45'in'45'block_2652 v1 v2
du_exec'45'addr'45'in'45'block_2652 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'addr'45'in'45'block_2652 v0 v1
  = if coe v1
      then coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_1078
                  (coe
                     du_writeReg_184 (d_regs_1062 (coe v3)) v0
                     (coe C_SV'45'Ptr_68 (coe v2)))
                  (coe d_stackMem_1064 (coe v3)) (coe d_heapMem_1066 (coe v3))
                  (coe d_halted_1068 (coe v3)) (coe d_ev'45'log_1070 (coe v3))
                  (coe d_left_1072 (coe v3)) (coe d_faulted_1074 (coe v3))
                  (coe d_rdead_1076 (coe v3)))
      else coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v3))
                  (coe d_stackMem_1064 (coe v3)) (coe d_heapMem_1066 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v3)) (coe d_left_1072 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v3)))
-- Once.CCC.Machine.SMCore.ExecFinal.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_2664 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'addr'45'at'45'resolved_2664 ~v0 v1 v2 v3 v4
  = du_exec'45'addr'45'at'45'resolved_2664 v1 v2 v3 v4
du_exec'45'addr'45'at'45'resolved_2664 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'addr'45'at'45'resolved_2664 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             (\ v5 ->
                coe
                  du_exec'45'addr'45'in'45'block_2652 v0
                  (coe
                     du_in'45'block'63'_2616 (coe v1)
                     (coe du_offsetLoc_90 (coe v4) (coe v2)))
                  (coe du_offsetLoc_90 (coe v4) (coe v2)) v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v4 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v4))
                  (coe d_stackMem_1064 (coe v4)) (coe d_heapMem_1066 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v4)) (coe d_left_1072 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.live-frames
d_live'45'frames_2684 ::
  T_AllocState_1424 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_2684 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1554 (coe v0))
         (coe d_frame'45'slots_1558 (coe v0)))
      (coe d_saved'45'frames_1556 (coe v0))
-- Once.CCC.Machine.SMCore.ExecFinal.in-window
d_in'45'window_2688 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_2688 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    du_win'45'pick_2440
                    (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__118 v0 v6 v2)
                    (coe ltInt (coe v3) (coe v7))
                    (coe d_in'45'window_2688 (coe v0) (coe v5) (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate
d_stack'45'gate_2704 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_2704 ~v0 v1 v2 = du_stack'45'gate_2704 v1 v2
du_stack'45'gate_2704 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_2704 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.CCC.Machine.SMCore.ExecFinal.live-size
d_live'45'size_2708 :: T_AllocState_1424 -> Integer -> Integer
d_live'45'size_2708 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1566 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1564 v0 v1)
-- Once.CCC.Machine.SMCore.ExecFinal.rec-at
d_rec'45'at_2714 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_2714 ~v0 v1 v2 = du_rec'45'at_2714 v1 v2
du_rec'45'at_2714 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_2714 v0 v1
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                (coe
                   MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48
                   (coe
                      MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14
                      (coe (0 :: Integer)))
                   (coe v1)))
-- Once.CCC.Machine.SMCore.ExecFinal.rec-gate
d_rec'45'gate_2718 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_2718 ~v0 v1 v2 = du_rec'45'gate_2718 v1 v2
du_rec'45'gate_2718 ::
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_2718 v0 v1
  = coe
      du_rec'45'at_2714 (coe d_next'45'heap'45'ref_1562 (coe v0))
      (coe v1)
-- Once.CCC.Machine.SMCore.ExecFinal.frame-gate
d_frame'45'gate_2724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_2724 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe
                    du_stack'45'gate_2704
                    (coe
                       d_in'45'window_2688 (coe v0)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe d_current'45'frame_1554 (coe v1))
                             (coe d_frame'45'slots_1558 (coe v1)))
                          (coe d_saved'45'frames_1556 (coe v1)))
                       (coe v5) (coe addInt (coe v2) (coe v6)))
                    (coe v4)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5 -> coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.heap-gate
d_heap'45'gate_2744 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_2744 ~v0 v1 = du_heap'45'gate_2744 v1
du_heap'45'gate_2744 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_2744 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2 -> coe v0
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate-or
d_stack'45'gate'45'or_2752 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_2752 ~v0 v1 ~v2
  = du_stack'45'gate'45'or_2752 v1
du_stack'45'gate'45'or_2752 ::
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_2752 v0
  = if coe v0
      then coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate-true
d_stack'45'gate'45'true_2762 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_2762 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.gate-or
d_gate'45'or_2774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_2774 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
        -> coe
             du_stack'45'gate'45'or_2752
             (coe
                d_in'45'window_2688 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe d_current'45'frame_1554 (coe v1))
                      (coe d_frame'45'slots_1558 (coe v1)))
                   (coe d_saved'45'frames_1556 (coe v1)))
                (coe v4) (coe addInt (coe v2) (coe v5)))
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.range-ok
d_range'45'ok_2790 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_2790 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                C_SV'45'Ptr_68 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
                         -> coe
                              d_in'45'window_2688 (coe v0) (coe v1) (coe v6)
                              (coe addInt (coe v4) (coe v7))
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> MAlonzo.RTE.mazUnreachableError
                C_SV'45'Tag_70 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                C_SV'45'Lit_74 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                C_SV'45'Code_76 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecFinal.ans-ok
d_ans'45'ok_2818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_2818 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                C_SV'45'Ptr_68 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
                         -> coe
                              d_in'45'window_2688 (coe v0) (coe v1) (coe v6)
                              (coe addInt (coe v4) (coe v7))
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> MAlonzo.RTE.mazUnreachableError
                C_SV'45'Tag_70 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                C_SV'45'Lit_74 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                C_SV'45'Code_76 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecFinal.same-frame
d_same'45'frame_2848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_2848 ~v0 ~v1 v2 v3 = du_same'45'frame_2848 v2 v3
du_same'45'frame_2848 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_2848 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe seq (coe v3) (coe v1)
             else coe seq (coe v3) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.after-arg
d_after'45'arg_2852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_2852 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
              coe
                (case coe v2 of
                   C_SV'45'Ptr_68 v6
                     -> case coe v6 of
                          MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v7 v8
                            -> case coe v3 of
                                 C_SV'45'Ptr_68 v9
                                   -> case coe v9 of
                                        MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v10 v11
                                          -> coe
                                               du_same'45'frame_2848
                                               (coe
                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__118
                                                  v0 v7 v10)
                                               (coe ltInt (coe addInt (coe v4) (coe v8)) (coe v11))
                                        _ -> coe v5
                                 _ -> coe v5
                          _ -> coe v5
                   _ -> coe v5))
-- Once.CCC.Machine.SMCore.ExecFinal.exec
d_exec_2866 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2428 -> T_LocState_1042 -> T_LocState_1042
d_exec_2866 v0 v1
  = case coe v1 of
      C_load_2432 v2 v3
        -> coe
             (\ v4 ->
                coe
                  du_exec'45'load'45'via'45'resolved_2516 v2
                  (coe du_resolveSourceExt_2398 (coe d_regs_1062 (coe v4)) (coe v3))
                  v4)
      C_store_2434 v2 v3
        -> coe
             (\ v4 ->
                coe
                  d_exec'45'store'45'via'45'resolved_2578 v0
                  (coe du_resolveSourceExt_2398 (coe d_regs_1062 (coe v4)) (coe v2))
                  (coe du_readReg_172 (coe d_regs_1062 (coe v4)) (coe v3)) v4)
      C_mov_2436 v2 v3
        -> coe
             (\ v4 ->
                coe
                  C_mkLocState_1078
                  (coe
                     du_writeReg_184 (d_regs_1062 (coe v4)) v2
                     (coe du_readReg_172 (coe d_regs_1062 (coe v4)) (coe v3)))
                  (coe d_stackMem_1064 (coe v4)) (coe d_heapMem_1066 (coe v4))
                  (coe d_halted_1068 (coe v4)) (coe d_ev'45'log_1070 (coe v4))
                  (coe d_left_1072 (coe v4)) (coe d_faulted_1074 (coe v4))
                  (coe d_rdead_1076 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-just
d_exec'45'load'45'just_2892 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_2892 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-nothing
d_exec'45'load'45'nothing_2898 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_2898 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.execList
d_execList_2900 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2428] -> T_LocState_1042 -> T_LocState_1042
d_execList_2900 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> let v5 = d_halted_1068 (coe v2) in
           coe
             (if coe v5
                then coe v2
                else coe
                       d_execList_2900 (coe v0) (coe v4) (coe d_exec_2866 v0 v3 v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame
d_clear'45'frame_2932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_2932 v0 = coe d_clear'45'frame_1700 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame-aux
d_clear'45'frame'45'aux_2934 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_2934 ~v0 = du_clear'45'frame'45'aux_2934
du_clear'45'frame'45'aux_2934 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_2934 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1694 v4 v5 v6
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame-just
d_clear'45'frame'45'just_2936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_2936 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.clearBlock
d_clearBlock_2938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_2938 ~v0 = du_clearBlock_2938
du_clearBlock_2938 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_2938 = coe du_clearBlock_1816
-- Once.CCC.Machine.SMCore.ExecLemmas._.clearBlock-aux
d_clearBlock'45'aux_2940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_2940 ~v0 = du_clearBlock'45'aux_2940
du_clearBlock'45'aux_2940 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_2940 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1812 v2 v3
-- Once.CCC.Machine.SMCore.ExecLemmas._.forgetHeapMem
d_forgetHeapMem_2942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_2942 ~v0 = du_forgetHeapMem_2942
du_forgetHeapMem_2942 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_2942 = coe du_forgetHeapMem_1800
-- Once.CCC.Machine.SMCore.ExecLemmas._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_2944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_2944 ~v0 = du_forgetHeapMem'45'aux_2944
du_forgetHeapMem'45'aux_2944 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_2944 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1796 v2 v3
-- Once.CCC.Machine.SMCore.ExecLemmas._.readHeapLoc
d_readHeapLoc_2946 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_2946 v0 v1 = coe d_heapMem_1066 v0 v1
-- Once.CCC.Machine.SMCore.ExecLemmas._.readLoc
d_readLoc_2948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_2948 ~v0 = du_readLoc_2948
du_readLoc_2948 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_2948 = coe du_readLoc_1644
-- Once.CCC.Machine.SMCore.ExecLemmas._.readStackLoc
d_readStackLoc_2950 ::
  T_LocState_1042 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_2950 v0 v1 v2 = coe d_stackMem_1064 v0 v1 v2
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeHeapMem
d_writeHeapMem_2952 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_2952 ~v0 = du_writeHeapMem_2952
du_writeHeapMem_2952 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_2952 = coe du_writeHeapMem_1782
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeHeapMem-aux
d_writeHeapMem'45'aux_2954 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_2954 ~v0 = du_writeHeapMem'45'aux_2954
du_writeHeapMem'45'aux_2954 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_2954 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1776 v2 v3 v4
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc
d_writeLoc_2956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042
d_writeLoc_2956 v0 = coe d_writeLoc_1842 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-halted
d_writeLoc'45'halted_2958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_2958 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_2960 ::
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_2960 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2962 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_1042 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2964 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2966 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-regs
d_writeLoc'45'regs_2968 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_2968 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_2970 ::
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_2970 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLocToHeap
d_writeLocToHeap_2972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1042
d_writeLocToHeap_2972 ~v0 = du_writeLocToHeap_2972
du_writeLocToHeap_2972 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1042
du_writeLocToHeap_2972 = coe du_writeLocToHeap_1834
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLocToStack
d_writeLocToStack_2974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_1042
d_writeLocToStack_2974 v0 = coe d_writeLocToStack_1824 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeStackMem
d_writeStackMem_2976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_2976 v0 = coe d_writeStackMem_1672 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeStackMem-aux
d_writeStackMem'45'aux_2978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_2978 ~v0 = du_writeStackMem'45'aux_2978
du_writeStackMem'45'aux_2978 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_2978 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1664 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.ExecLemmas._.after-arg
d_after'45'arg_2982 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_2982 v0 = coe d_after'45'arg_2852 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.ans-ok
d_ans'45'ok_2984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_2984 v0 = coe d_ans'45'ok_2818 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec
d_exec_2986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2428 -> T_LocState_1042 -> T_LocState_1042
d_exec_2986 v0 = coe d_exec_2866 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_2988 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'addr'45'at'45'resolved_2988 ~v0
  = du_exec'45'addr'45'at'45'resolved_2988
du_exec'45'addr'45'at'45'resolved_2988 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'addr'45'at'45'resolved_2988
  = coe du_exec'45'addr'45'at'45'resolved_2664
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_2990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'addr'45'in'45'block_2990 ~v0
  = du_exec'45'addr'45'in'45'block_2990
du_exec'45'addr'45'in'45'block_2990 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'addr'45'in'45'block_2990
  = coe du_exec'45'addr'45'in'45'block_2652
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_2992 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'at'45'resolved_2992 ~v0
  = du_exec'45'load'45'at'45'resolved_2992
du_exec'45'load'45'at'45'resolved_2992 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'at'45'resolved_2992
  = coe du_exec'45'load'45'at'45'resolved_2600
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-just
d_exec'45'load'45'just_2994 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_2994 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-nothing
d_exec'45'load'45'nothing_2996 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_2996 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_2998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'via'45'resolved_2998 ~v0
  = du_exec'45'load'45'via'45'resolved_2998
du_exec'45'load'45'via'45'resolved_2998 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'via'45'resolved_2998
  = coe du_exec'45'load'45'via'45'resolved_2516
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-with-value
d_exec'45'load'45'with'45'value_3000 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'with'45'value_3000 ~v0
  = du_exec'45'load'45'with'45'value_3000
du_exec'45'load'45'with'45'value_3000 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'with'45'value_3000
  = coe du_exec'45'load'45'with'45'value_2504
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_3002 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'at'45'resolved_3002 v0
  = coe d_exec'45'store'45'at'45'resolved_2634 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-in-block
d_exec'45'store'45'in'45'block_3004 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'in'45'block_3004 v0
  = coe d_exec'45'store'45'in'45'block_2624 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_3006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'via'45'resolved_3006 v0
  = coe d_exec'45'store'45'via'45'resolved_2578 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.execList
d_execList_3008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2428] -> T_LocState_1042 -> T_LocState_1042
d_execList_3008 v0 = coe d_execList_2900 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.frame-gate
d_frame'45'gate_3010 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_3010 v0 = coe d_frame'45'gate_2724 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.gate-or
d_gate'45'or_3012 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_3012 v0 = coe d_gate'45'or_2774 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.heap-gate
d_heap'45'gate_3014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_3014 ~v0 = du_heap'45'gate_3014
du_heap'45'gate_3014 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_3014 = coe du_heap'45'gate_2744
-- Once.CCC.Machine.SMCore.ExecLemmas._.in-block?
d_in'45'block'63'_3016 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_3016 ~v0 = du_in'45'block'63'_3016
du_in'45'block'63'_3016 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_3016 = coe du_in'45'block'63'_2616
-- Once.CCC.Machine.SMCore.ExecLemmas._.in-window
d_in'45'window_3018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_3018 v0 = coe d_in'45'window_2688 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.live-frames
d_live'45'frames_3020 ::
  T_AllocState_1424 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_3020 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1554 (coe v0))
         (coe d_frame'45'slots_1558 (coe v0)))
      (coe d_saved'45'frames_1556 (coe v0))
-- Once.CCC.Machine.SMCore.ExecLemmas._.live-size
d_live'45'size_3022 :: T_AllocState_1424 -> Integer -> Integer
d_live'45'size_3022 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1566 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1564 v0 v1)
-- Once.CCC.Machine.SMCore.ExecLemmas._.range-ok
d_range'45'ok_3024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_3024 v0 = coe d_range'45'ok_2790 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-at
d_rec'45'at_3026 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_3026 ~v0 = du_rec'45'at_3026
du_rec'45'at_3026 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_3026 = coe du_rec'45'at_2714
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-forget
d_rec'45'forget_3028 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_rec'45'forget_3028 ~v0 = du_rec'45'forget_3028
du_rec'45'forget_3028 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_rec'45'forget_3028 = coe du_rec'45'forget_2562
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-gate
d_rec'45'gate_3030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_3030 ~v0 = du_rec'45'gate_3030
du_rec'45'gate_3030 ::
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_3030 = coe du_rec'45'gate_2718
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-load
d_rec'45'load_3032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_rec'45'load_3032 ~v0 = du_rec'45'load_3032
du_rec'45'load_3032 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_rec'45'load_3032 = coe du_rec'45'load_2546
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-load-value
d_rec'45'load'45'value_3034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1042 -> T_LocState_1042
d_rec'45'load'45'value_3034 ~v0 = du_rec'45'load'45'value_3034
du_rec'45'load'45'value_3034 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1042 -> T_LocState_1042
du_rec'45'load'45'value_3034 = coe du_rec'45'load'45'value_2528
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-store
d_rec'45'store_3036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_rec'45'store_3036 v0 = coe d_rec'45'store_2588 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.same-frame
d_same'45'frame_3038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_3038 ~v0 = du_same'45'frame_3038
du_same'45'frame_3038 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_3038 v0 v1 v2 = coe du_same'45'frame_2848 v1 v2
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate
d_stack'45'gate_3040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_3040 ~v0 = du_stack'45'gate_3040
du_stack'45'gate_3040 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_3040 = coe du_stack'45'gate_2704
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate-or
d_stack'45'gate'45'or_3042 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_3042 ~v0 = du_stack'45'gate'45'or_3042
du_stack'45'gate'45'or_3042 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_3042 v0 v1
  = coe du_stack'45'gate'45'or_2752 v0
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate-true
d_stack'45'gate'45'true_3044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_3044 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.resolved-readLoc
d_resolved'45'readLoc_3046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 -> T_LocSourceExt_2380 -> Maybe T_StoredValue_64
d_resolved'45'readLoc_3046 ~v0 v1 v2
  = du_resolved'45'readLoc_3046 v1 v2
du_resolved'45'readLoc_3046 ::
  T_LocState_1042 -> T_LocSourceExt_2380 -> Maybe T_StoredValue_64
du_resolved'45'readLoc_3046 v0 v1
  = let v2
          = coe
              du_resolveSourceExt_2398 (coe d_regs_1062 (coe v0)) (coe v1) in
    coe
      (case coe v2 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> coe du_readLoc_1644 (coe v0) (coe v3)
         MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecLemmas.load-result
d_load'45'result_3076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2380 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'result_3076 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-reg
d_load'45'preserves'45'reg_3146 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2380 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'reg_3146 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-failed-resolve-preserves
d_load'45'failed'45'resolve'45'preserves_3222 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2380 ->
  T_LocState_1042 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'failed'45'resolve'45'preserves_3222 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-failed-read-preserves
d_load'45'failed'45'read'45'preserves_3252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2380 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'failed'45'read'45'preserves_3252 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-stackMem
d_load'45'preserves'45'stackMem_3308 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2380 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'stackMem_3308 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-heapMem
d_load'45'preserves'45'heapMem_3360 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2380 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'heapMem_3360 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-result
d_mov'45'result_3412 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'result_3412 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-reg
d_mov'45'preserves'45'reg_3428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_1042 ->
  T_AbstractReg_54 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'reg_3428 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-stackMem
d_mov'45'preserves'45'stackMem_3446 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'stackMem_3446 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-heapMem
d_mov'45'preserves'45'heapMem_3460 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'heapMem_3460 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-halted
d_load'45'preserves'45'halted_3478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2380 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'halted_3478 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-no-halt
d_load'45'no'45'halt_3544 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2380 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'no'45'halt_3544 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.readLoc-stackMem-eq
d_readLoc'45'stackMem'45'eq_3568 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_readLoc'45'stackMem'45'eq_3568 = erased
-- Once.CCC.Machine.SMCore.FlatCtrl
d_FlatCtrl_3596 = ()
data T_FlatCtrl_3596
  = C_c'45'label_3598 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'jmp_3600 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'branch'45'tag'45'zero_3602 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'branch'45'reg_3604 T_Cond_834 Bool
                              MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'entry_3606 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
                      Integer |
    C_c'45'ret_3608 Integer |
    C_c'45'call'45'fn_3610 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 |
    C_c'45'start_3612 Integer Integer | C_c'45'leave_3614 |
    C_c'45'push_3616 T_AbstractReg_54 |
    C_c'45'pop_3618 T_AbstractReg_54 |
    C_c'45'push'45'at_3620 T_AbstractReg_54 Integer |
    C_c'45'keep_3622 T_AbstractReg_54 |
    C_c'45'call'45'top_3624 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
-- Once.CCC.Machine.SMCore.rec-size
d_rec'45'size_3632 :: Integer
d_rec'45'size_3632 = coe (64 :: Integer)
-- Once.CCC.Machine.SMCore.RecW
d_RecW_3634 :: Integer -> ()
d_RecW_3634 = erased
-- Once.CCC.Machine.SMCore.recw-<
d_recw'45''60'_3640 ::
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_recw'45''60'_3640 ~v0 v1 = du_recw'45''60'_3640 v1
du_recw'45''60'_3640 ::
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_recw'45''60'_3640 v0 = coe v0
-- Once.CCC.Machine.SMCore.start-stack-words
d_start'45'stack'45'words_3646 :: Integer
d_start'45'stack'45'words_3646 = coe (32768 :: Integer)
-- Once.CCC.Machine.SMCore.Room
d_Room_3648 = ()
data T_Room_3648 = C_room_3658 Integer Integer
-- Once.CCC.Machine.SMCore.Room.room-h
d_room'45'h_3654 :: T_Room_3648 -> Integer
d_room'45'h_3654 v0
  = case coe v0 of
      C_room_3658 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Room.room-s
d_room'45's_3656 :: T_Room_3648 -> Integer
d_room'45's_3656 v0
  = case coe v0 of
      C_room_3658 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Place
d_Place_3660 = ()
data T_Place_3660
  = C_p'45'slot_3662 Integer |
    C_p'45'at_3664 T_AbstractReg_54 Integer | C_p'45'rec_3666 Integer
-- Once.CCC.Machine.SMCore.Src
d_Src_3668 = ()
data T_Src_3668
  = C_s'45'reg_3670 T_AbstractReg_54 |
    C_s'45'word_3672 T_Place_3660 | C_s'45'addr'45'slot_3674 Integer |
    C_s'45'addr'45'at_3676 T_AbstractReg_54 Integer |
    C_s'45'tag_3678 Integer |
    C_s'45'const_3684 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                      MAlonzo.Code.Once.Type.T_FitsInReg_24 AgdaAny |
    C_s'45'code_3686 MAlonzo.Code.Once.CCC.Label.T_LabelId_6
-- Once.CCC.Machine.SMCore.AbstractInstr
d_AbstractInstr_3688 = ()
data T_AbstractInstr_3688
  = C_instr'45'load_3690 T_Src_3668 T_AbstractReg_54 |
    C_instr'45'store_3692 T_AbstractReg_54 T_Place_3660 |
    C_instr'45'call'45'closure_3694 |
    C_instr'45'sigop_3700 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                          MAlonzo.Code.Once.Spec.Type.T_Ty_8
                          MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 |
    C_instr'45'save'45'closure'45'reg_3702 |
    C_instr'45'alloc'45'heap_3704 T_AbstractReg_54 Integer |
    C_instr'45'reg'45'op_3706 T_RegOp_844 |
    C_instr'45'ctrl_3708 T_FlatCtrl_3596 |
    C_instr'45'free'45'heap_3710 Integer |
    C_instr'45'room_3712 T_Room_3648 |
    C_instr'45'free'45'chain_3714 Integer |
    C_instr'45'list_3716 T_ListOp_858
-- Once.CCC.Machine.SMCore.free-link
d_free'45'link_3718 :: Integer
d_free'45'link_3718 = coe (0 :: Integer)
-- Once.CCC.Machine.SMCore.CallI
d_CallI_3774 :: T_AbstractInstr_3688 -> ()
d_CallI_3774 = erased
-- Once.CCC.Machine.SMCore.AbstractTrace
d_AbstractTrace_3776 :: ()
d_AbstractTrace_3776 = erased
-- Once.CCC.Machine.SMCore.cmp-opnd
d_cmp'45'opnd_3778 :: T_AbstractInstr_3688 -> Maybe T_ROpnd_784
d_cmp'45'opnd_3778 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         C_instr'45'ctrl_3708 v2
           -> case coe v2 of
                C_c'45'branch'45'reg_3604 v3 v4 v5
                  -> case coe v3 of
                       C_cd'45'cmp_838 v6 v7 v8
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v8)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.zfRoot
d_zfRoot_3794 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_zfRoot_3794 ~v0 ~v1 v2 = du_zfRoot_3794 v2
du_zfRoot_3794 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_zfRoot_3794 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.Arith.Type.C_NInt_8
                  -> case coe v4 of
                       MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v8 v9
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28 v8 v9
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.ZfWriter
d_ZfWriter_3796 a0 a1 = ()
data T_ZfWriter_3796 = C_zw_3808
-- Once.CCC.Machine.SMCore.FitAt
d_FitAt_3810 :: Bool -> Maybe T_ROpnd_784 -> ()
d_FitAt_3810 = erased
-- Once.CCC.Machine.SMCore.CmpFit
d_CmpFit_3818 :: Bool -> T_AbstractInstr_3688 -> ()
d_CmpFit_3818 = erased
-- Once.CCC.Machine.SMCore.CompUnit
d_CompUnit_3824 = ()
data T_CompUnit_3824
  = C_unit_3838 Integer [T_AbstractInstr_3688]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.CCC.Machine.SMCore.CompUnit.entry-budget
d_entry'45'budget_3832 :: T_CompUnit_3824 -> Integer
d_entry'45'budget_3832 v0
  = case coe v0 of
      C_unit_3838 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.CompUnit.entry
d_entry_3834 :: T_CompUnit_3824 -> [T_AbstractInstr_3688]
d_entry_3834 v0
  = case coe v0 of
      C_unit_3838 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.CompUnit.blocks
d_blocks_3836 ::
  T_CompUnit_3824 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_blocks_3836 v0
  = case coe v0 of
      C_unit_3838 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.block-layout
d_block'45'layout_3840 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [T_AbstractInstr_3688]
d_block'45'layout_3840 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       C_instr'45'ctrl_3708
                       (coe
                          C_c'45'entry_3606
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v1))
                          (coe v3)))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe C_instr'45'ctrl_3708 (coe C_c'45'ret_3608 (coe v3)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.blocks-layout
d_blocks'45'layout_3848 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [T_AbstractInstr_3688]
d_blocks'45'layout_3848 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_block'45'layout_3840 (coe v1))
             (coe d_blocks'45'layout_3848 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.blocks-layout-++
d_blocks'45'layout'45''43''43'_3858 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_blocks'45'layout'45''43''43'_3858 = erased
-- Once.CCC.Machine.SMCore.link
d_link_3870 :: T_CompUnit_3824 -> [T_AbstractInstr_3688]
d_link_3870 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3834 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            C_instr'45'ctrl_3708
            (coe C_c'45'ret_3608 (coe d_entry'45'budget_3832 (coe v0))))
         (coe d_blocks'45'layout_3848 (coe d_blocks_3836 (coe v0))))
-- Once.CCC.Machine.SMCore.link-top
d_link'45'top_3874 :: T_CompUnit_3824 -> [T_AbstractInstr_3688]
d_link'45'top_3874 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3834 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe C_instr'45'ctrl_3708 (coe C_c'45'leave_3614))
         (coe d_blocks'45'layout_3848 (coe d_blocks_3836 (coe v0))))
-- Once.CCC.Machine.SMCore.link-pre
d_link'45'pre_3878 ::
  T_CompUnit_3824 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> [T_AbstractInstr_3688]
d_link'45'pre_3878 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3834 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            C_instr'45'ctrl_3708
            (coe C_c'45'ret_3608 (coe d_entry'45'budget_3832 (coe v0))))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe d_blocks'45'layout_3848 (coe v1))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  C_instr'45'ctrl_3708
                  (coe
                     C_c'45'entry_3606
                     (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
                     (coe v3)))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Machine.SMCore.link-post
d_link'45'post_3888 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [T_AbstractInstr_3688]
d_link'45'post_3888 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe C_instr'45'ctrl_3708 (coe C_c'45'ret_3608 (coe v1)))
      (coe d_blocks'45'layout_3848 (coe v0))
-- Once.CCC.Machine.SMCore.link-block-split
d_link'45'block'45'split_3906 ::
  T_CompUnit_3824 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_AbstractInstr_3688] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_link'45'block'45'split_3906 = erased
-- Once.CCC.Machine.SMCore._.inner
d_inner_3926 ::
  T_CompUnit_3824 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_AbstractInstr_3688] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inner_3926 = erased
-- Once.CCC.Machine.SMCore.in-memory?
d_in'45'memory'63'_3934 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Bool
d_in'45'memory'63'_3934 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.in-memory-nofit
d_in'45'memory'45'nofit_3946 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_in'45'memory'45'nofit_3946 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame
d_clear'45'frame_4018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_4018 v0 = coe d_clear'45'frame_1700 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame-aux
d_clear'45'frame'45'aux_4020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_4020 ~v0 = du_clear'45'frame'45'aux_4020
du_clear'45'frame'45'aux_4020 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_4020 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1694 v4 v5 v6
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame-just
d_clear'45'frame'45'just_4022 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_4022 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.clearBlock
d_clearBlock_4024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_4024 ~v0 = du_clearBlock_4024
du_clearBlock_4024 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_4024 = coe du_clearBlock_1816
-- Once.CCC.Machine.SMCore.AbstractExec._.clearBlock-aux
d_clearBlock'45'aux_4026 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_4026 ~v0 = du_clearBlock'45'aux_4026
du_clearBlock'45'aux_4026 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_4026 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1812 v2 v3
-- Once.CCC.Machine.SMCore.AbstractExec._.forgetHeapMem
d_forgetHeapMem_4028 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_4028 ~v0 = du_forgetHeapMem_4028
du_forgetHeapMem_4028 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_4028 = coe du_forgetHeapMem_1800
-- Once.CCC.Machine.SMCore.AbstractExec._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_4030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_4030 ~v0 = du_forgetHeapMem'45'aux_4030
du_forgetHeapMem'45'aux_4030 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_4030 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1796 v2 v3
-- Once.CCC.Machine.SMCore.AbstractExec._.readHeapLoc
d_readHeapLoc_4032 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_4032 v0 v1 = coe d_heapMem_1066 v0 v1
-- Once.CCC.Machine.SMCore.AbstractExec._.readLoc
d_readLoc_4034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_4034 ~v0 = du_readLoc_4034
du_readLoc_4034 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_4034 = coe du_readLoc_1644
-- Once.CCC.Machine.SMCore.AbstractExec._.readStackLoc
d_readStackLoc_4036 ::
  T_LocState_1042 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_4036 v0 v1 v2 = coe d_stackMem_1064 v0 v1 v2
-- Once.CCC.Machine.SMCore.AbstractExec._.writeHeapMem
d_writeHeapMem_4038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_4038 ~v0 = du_writeHeapMem_4038
du_writeHeapMem_4038 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_4038 = coe du_writeHeapMem_1782
-- Once.CCC.Machine.SMCore.AbstractExec._.writeHeapMem-aux
d_writeHeapMem'45'aux_4040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_4040 ~v0 = du_writeHeapMem'45'aux_4040
du_writeHeapMem'45'aux_4040 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_4040 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1776 v2 v3 v4
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc
d_writeLoc_4042 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042
d_writeLoc_4042 v0 = coe d_writeLoc_1842 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-halted
d_writeLoc'45'halted_4044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_4044 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_4046 ::
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_4046 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_4048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_4048 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_4050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_1042 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_4050 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_4052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_4052 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-regs
d_writeLoc'45'regs_4054 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_4054 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_4056 ::
  T_LocState_1042 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_4056 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLocToHeap
d_writeLocToHeap_4058 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1042
d_writeLocToHeap_4058 ~v0 = du_writeLocToHeap_4058
du_writeLocToHeap_4058 ::
  T_LocState_1042 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1042
du_writeLocToHeap_4058 = coe du_writeLocToHeap_1834
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLocToStack
d_writeLocToStack_4060 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_1042
d_writeLocToStack_4060 v0 = coe d_writeLocToStack_1824 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeStackMem
d_writeStackMem_4062 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_4062 v0 = coe d_writeStackMem_1672 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeStackMem-aux
d_writeStackMem'45'aux_4064 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_4064 ~v0 = du_writeStackMem'45'aux_4064
du_writeStackMem'45'aux_4064 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_4064 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1664 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.AbstractExec._.after-arg
d_after'45'arg_4068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_4068 v0 = coe d_after'45'arg_2852 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.ans-ok
d_ans'45'ok_4070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_4070 v0 = coe d_ans'45'ok_2818 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec
d_exec_4072 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2428 -> T_LocState_1042 -> T_LocState_1042
d_exec_4072 v0 = coe d_exec_2866 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_4074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'addr'45'at'45'resolved_4074 ~v0
  = du_exec'45'addr'45'at'45'resolved_4074
du_exec'45'addr'45'at'45'resolved_4074 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'addr'45'at'45'resolved_4074
  = coe du_exec'45'addr'45'at'45'resolved_2664
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_4076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'addr'45'in'45'block_4076 ~v0
  = du_exec'45'addr'45'in'45'block_4076
du_exec'45'addr'45'in'45'block_4076 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'addr'45'in'45'block_4076
  = coe du_exec'45'addr'45'in'45'block_2652
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_4078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'at'45'resolved_4078 ~v0
  = du_exec'45'load'45'at'45'resolved_4078
du_exec'45'load'45'at'45'resolved_4078 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'at'45'resolved_4078
  = coe du_exec'45'load'45'at'45'resolved_2600
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-just
d_exec'45'load'45'just_4080 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_4080 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-nothing
d_exec'45'load'45'nothing_4082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_1042 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_4082 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_4084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'via'45'resolved_4084 ~v0
  = du_exec'45'load'45'via'45'resolved_4084
du_exec'45'load'45'via'45'resolved_4084 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'via'45'resolved_4084
  = coe du_exec'45'load'45'via'45'resolved_2516
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-with-value
d_exec'45'load'45'with'45'value_4086 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'load'45'with'45'value_4086 ~v0
  = du_exec'45'load'45'with'45'value_4086
du_exec'45'load'45'with'45'value_4086 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
du_exec'45'load'45'with'45'value_4086
  = coe du_exec'45'load'45'with'45'value_2504
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_4088 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'at'45'resolved_4088 v0
  = coe d_exec'45'store'45'at'45'resolved_2634 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-in-block
d_exec'45'store'45'in'45'block_4090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'in'45'block_4090 v0
  = coe d_exec'45'store'45'in'45'block_2624 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_4092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_exec'45'store'45'via'45'resolved_4092 v0
  = coe d_exec'45'store'45'via'45'resolved_2578 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.execList
d_execList_4094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2428] -> T_LocState_1042 -> T_LocState_1042
d_execList_4094 v0 = coe d_execList_2900 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.frame-gate
d_frame'45'gate_4096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_4096 v0 = coe d_frame'45'gate_2724 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.gate-or
d_gate'45'or_4098 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_4098 v0 = coe d_gate'45'or_2774 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.heap-gate
d_heap'45'gate_4100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_4100 ~v0 = du_heap'45'gate_4100
du_heap'45'gate_4100 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_4100 = coe du_heap'45'gate_2744
-- Once.CCC.Machine.SMCore.AbstractExec._.in-block?
d_in'45'block'63'_4102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_4102 ~v0 = du_in'45'block'63'_4102
du_in'45'block'63'_4102 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_4102 = coe du_in'45'block'63'_2616
-- Once.CCC.Machine.SMCore.AbstractExec._.in-window
d_in'45'window_4104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_4104 v0 = coe d_in'45'window_2688 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.live-frames
d_live'45'frames_4106 ::
  T_AllocState_1424 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_4106 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1554 (coe v0))
         (coe d_frame'45'slots_1558 (coe v0)))
      (coe d_saved'45'frames_1556 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.live-size
d_live'45'size_4108 :: T_AllocState_1424 -> Integer -> Integer
d_live'45'size_4108 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1566 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1564 v0 v1)
-- Once.CCC.Machine.SMCore.AbstractExec._.range-ok
d_range'45'ok_4110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_4110 v0 = coe d_range'45'ok_2790 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-at
d_rec'45'at_4112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_4112 ~v0 = du_rec'45'at_4112
du_rec'45'at_4112 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_4112 = coe du_rec'45'at_2714
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-forget
d_rec'45'forget_4114 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_rec'45'forget_4114 ~v0 = du_rec'45'forget_4114
du_rec'45'forget_4114 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_rec'45'forget_4114 = coe du_rec'45'forget_2562
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-gate
d_rec'45'gate_4116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_4116 ~v0 = du_rec'45'gate_4116
du_rec'45'gate_4116 ::
  T_AllocState_1424 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_4116 = coe du_rec'45'gate_2718
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-load
d_rec'45'load_4118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_rec'45'load_4118 ~v0 = du_rec'45'load_4118
du_rec'45'load_4118 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
du_rec'45'load_4118 = coe du_rec'45'load_2546
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-load-value
d_rec'45'load'45'value_4120 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1042 -> T_LocState_1042
d_rec'45'load'45'value_4120 ~v0 = du_rec'45'load'45'value_4120
du_rec'45'load'45'value_4120 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1042 -> T_LocState_1042
du_rec'45'load'45'value_4120 = coe du_rec'45'load'45'value_2528
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-store
d_rec'45'store_4122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_1042 -> T_LocState_1042
d_rec'45'store_4122 v0 = coe d_rec'45'store_2588 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.same-frame
d_same'45'frame_4124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_4124 ~v0 = du_same'45'frame_4124
du_same'45'frame_4124 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_4124 v0 v1 v2 = coe du_same'45'frame_2848 v1 v2
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate
d_stack'45'gate_4126 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_4126 ~v0 = du_stack'45'gate_4126
du_stack'45'gate_4126 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_4126 = coe du_stack'45'gate_2704
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate-or
d_stack'45'gate'45'or_4128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_4128 ~v0 = du_stack'45'gate'45'or_4128
du_stack'45'gate'45'or_4128 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_4128 v0 v1
  = coe du_stack'45'gate'45'or_2752 v0
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate-true
d_stack'45'gate'45'true_4130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_4130 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-with-value
d_exec'45'load'45'from'45'slot'45'with'45'value_4132 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'load'45'from'45'slot'45'with'45'value_4132 ~v0 v1 v2 v3
  = du_exec'45'load'45'from'45'slot'45'with'45'value_4132 v1 v2 v3
du_exec'45'load'45'from'45'slot'45'with'45'value_4132 ::
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'load'45'from'45'slot'45'with'45'value_4132 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_exec'45'load'45'with'45'value_2504 (coe C_Output_58) v0 v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-with-value
d_exec'45'restore'45'input'45'with'45'value_4140 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'restore'45'input'45'with'45'value_4140 ~v0 v1 v2 v3
  = du_exec'45'restore'45'input'45'with'45'value_4140 v1 v2 v3
du_exec'45'restore'45'input'45'with'45'value_4140 ::
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'restore'45'input'45'with'45'value_4140 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_exec'45'load'45'with'45'value_2504 (coe C_Input1_56) v0 v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-just
d_exec'45'load'45'from'45'slot'45'just_4154 ::
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'from'45'slot'45'just_4154 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-nothing
d_exec'45'load'45'from'45'slot'45'nothing_4160 ::
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'from'45'slot'45'nothing_4160 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-just
d_exec'45'restore'45'input'45'just_4168 ::
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'restore'45'input'45'just_4168 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-nothing
d_exec'45'restore'45'input'45'nothing_4174 ::
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'restore'45'input'45'nothing_4174 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.unit-storedvalue
d_unit'45'storedvalue_4176 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64
d_unit'45'storedvalue_4176 ~v0 = du_unit'45'storedvalue_4176
du_unit'45'storedvalue_4176 :: T_StoredValue_64
du_unit'45'storedvalue_4176
  = coe
      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.combine-typed
d_combine'45'typed_4182 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe AgdaAny ->
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_combine'45'typed_4182 ~v0 ~v1 ~v2 v3 v4
  = du_combine'45'typed_4182 v3 v4
du_combine'45'typed_4182 ::
  Maybe AgdaAny ->
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_combine'45'typed_4182 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v1 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-int
d_readTyped'45'int_4188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 -> Maybe Integer
d_readTyped'45'int_4188 ~v0 v1 = du_readTyped'45'int_4188 v1
du_readTyped'45'int_4188 :: Maybe T_StoredValue_64 -> Maybe Integer
du_readTyped'45'int_4188 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_SV'45'Ptr_68 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Tag_70 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Lit_74 v2 v3 v4
               -> case coe v3 of
                    MAlonzo.Code.Once.Type.C_fits'45'int_26
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                    MAlonzo.Code.Once.Type.C_fits'45'float_28
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_SV'45'Code_76 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-float
d_readTyped'45'float_4192 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 -> Maybe Integer
d_readTyped'45'float_4192 ~v0 v1 = du_readTyped'45'float_4192 v1
du_readTyped'45'float_4192 ::
  Maybe T_StoredValue_64 -> Maybe Integer
du_readTyped'45'float_4192 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_SV'45'Ptr_68 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Tag_70 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Lit_74 v2 v3 v4
               -> case coe v3 of
                    MAlonzo.Code.Once.Type.C_fits'45'int_26
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    MAlonzo.Code.Once.Type.C_fits'45'float_28
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_SV'45'Code_76 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-cell
d_readTyped'45'cell_4198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 -> Maybe AgdaAny
d_readTyped'45'cell_4198 ~v0 ~v1 v2 v3 v4
  = du_readTyped'45'cell_4198 v2 v3 v4
du_readTyped'45'cell_4198 ::
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 -> Maybe AgdaAny
du_readTyped'45'cell_4198 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             C_SV'45'Ptr_68 v4 -> coe v0 v4
             C_SV'45'Tag_70 v4 -> coe v1 v3
             C_SV'45'Lit_74 v4 v5 v6 -> coe v1 v3
             C_SV'45'Code_76 v4 -> coe v1 v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-pair
d_readTyped'45'pair_4234 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_readTyped'45'pair_4234 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_readTyped'45'pair_4234 v3 v4 v5 v6 v7 v8
du_readTyped'45'pair_4234 ::
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_readTyped'45'pair_4234 v0 v1 v2 v3 v4 v5
  = coe
      du_combine'45'typed_4182
      (coe du_readTyped'45'cell_4198 (coe v0) (coe v2) (coe v4))
      (coe du_readTyped'45'cell_4198 (coe v1) (coe v3) (coe v5))
-- Once.CCC.Machine.SMCore.AbstractExec.readReg-typed
d_readReg'45'typed_4250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_StoredValue_64 -> Maybe AgdaAny
d_readReg'45'typed_4250 ~v0 v1 v2 = du_readReg'45'typed_4250 v1 v2
du_readReg'45'typed_4250 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_StoredValue_64 -> Maybe AgdaAny
du_readReg'45'typed_4250 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         MAlonzo.Code.Once.Spec.Type.C_Int_32
           -> case coe v1 of
                C_SV'45'Lit_74 v3 v4 v5
                  -> case coe v4 of
                       MAlonzo.Code.Once.Type.C_fits'45'int_26
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
                       _ -> coe v2
                _ -> coe v2
         MAlonzo.Code.Once.Spec.Type.C_Float_34
           -> case coe v1 of
                C_SV'45'Lit_74 v3 v4 v5
                  -> case coe v4 of
                       MAlonzo.Code.Once.Type.C_fits'45'float_28
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-sum
d_readTyped'45'sum_4260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_readTyped'45'sum_4260 ~v0 ~v1 ~v2 v3 v4 v5 v6
  = du_readTyped'45'sum_4260 v3 v4 v5 v6
du_readTyped'45'sum_4260 ::
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_readTyped'45'sum_4260 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             C_SV'45'Ptr_68 v5
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Tag_70 v5
               -> case coe v5 of
                    0 -> coe
                           MAlonzo.Code.Data.Maybe.Base.du_map_64
                           (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38) (coe v0 v3)
                    1 -> coe
                           MAlonzo.Code.Data.Maybe.Base.du_map_64
                           (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42) (coe v1 v3)
                    _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Lit_74 v5 v6 v7
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Code_76 v5
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.tsize
d_tsize_4304 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
d_tsize_4304 ~v0 v1 = du_tsize_4304 v1
du_tsize_4304 :: MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
du_tsize_4304 v0
  = let v1 = 1 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe (0 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe (0 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe
                addInt (coe du_tsize_4304 (coe v2)) (coe du_tsize_4304 (coe v3))
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe du_tsize_4304 (coe v2)) (coe du_tsize_4304 (coe v3)))
         MAlonzo.Code.Once.Spec.Type.C_Int_32 -> coe (1 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C_Float_34 -> coe (1 :: Integer)
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped
d_readTyped_4316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> Maybe AgdaAny
d_readTyped_4316 ~v0 v1 v2 v3 = du_readTyped_4316 v1 v2 v3
du_readTyped_4316 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> Maybe AgdaAny
du_readTyped_4316 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v4 v5
           -> coe
                du_combine'45'typed_4182
                (coe du_readTyped_4316 (coe v4) (coe v1) (coe v2))
                (coe
                   du_readTyped_4316 (coe v5)
                   (coe du_offsetLoc_90 (coe v1) (coe du_tsize_4304 (coe v4)))
                   (coe v2))
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v4 v5
           -> coe
                du_readTyped'45'sum_4260
                (coe
                   (\ v6 ->
                      coe
                        du_readTyped_4316 (coe v4) (coe du_sucLoc_80 (coe v1)) (coe v2)))
                (coe
                   (\ v6 ->
                      coe
                        du_readTyped_4316 (coe v5) (coe du_sucLoc_80 (coe v1)) (coe v2)))
                (coe du_readLoc_1644 (coe v2) (coe v1))
                (coe du_readLoc_1644 (coe v2) (coe du_sucLoc_80 (coe v1)))
         MAlonzo.Code.Once.Spec.Type.C_Int_32
           -> coe
                du_readTyped'45'int_4188 (coe du_readLoc_1644 (coe v2) (coe v1))
         MAlonzo.Code.Once.Spec.Type.C_Float_34
           -> coe
                du_readTyped'45'float_4192 (coe du_readLoc_1644 (coe v2) (coe v1))
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.AbstractExec.zero-word
d_zero'45'word_4354 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64
d_zero'45'word_4354 ~v0 = du_zero'45'word_4354
du_zero'45'word_4354 :: T_StoredValue_64
du_zero'45'word_4354
  = coe
      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.writeZeros
d_writeZeros_4356 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_writeZeros_4356 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_writeZeros_4356 (coe v0) (coe v4) (coe du_sucLoc_80 (coe v2))
                (coe
                   d_writeLoc_1842 (coe v0) (coe v3) (coe v2)
                   (coe du_zero'45'word_4354)))
-- Once.CCC.Machine.SMCore.AbstractExec.writeTyped
d_writeTyped_4370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> T_LocState_1042
d_writeTyped_4370 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v4
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    d_writeTyped_4370 (coe v0) (coe v6) (coe v8)
                    (coe du_offsetLoc_90 (coe v3) (coe du_tsize_4304 (coe v5)))
                    (coe
                       d_writeTyped_4370 (coe v0) (coe v5) (coe v7) (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v5 v6
        -> case coe v2 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
               -> coe
                    d_writeZeros_4356 (coe v0)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4304 (coe v5)) (coe du_tsize_4304 (coe v6)))
                       (coe du_tsize_4304 (coe v5)))
                    (coe
                       du_offsetLoc_90 (coe v3)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4304 (coe v5))))
                    (coe
                       d_writeTyped_4370 (coe v0) (coe v5) (coe v7)
                       (coe du_sucLoc_80 (coe v3))
                       (coe
                          d_writeLoc_1842 (coe v0) (coe v4) (coe v3)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer)))))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
               -> coe
                    d_writeZeros_4356 (coe v0)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4304 (coe v5)) (coe du_tsize_4304 (coe v6)))
                       (coe du_tsize_4304 (coe v6)))
                    (coe
                       du_offsetLoc_90 (coe v3)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4304 (coe v6))))
                    (coe
                       d_writeTyped_4370 (coe v0) (coe v6) (coe v7)
                       (coe du_sucLoc_80 (coe v3))
                       (coe
                          d_writeLoc_1842 (coe v0) (coe v4) (coe v3)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe
             d_writeLoc_1842 (coe v0) (coe v4) (coe v3)
             (coe
                C_SV'45'Lit_74 (coe v1)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v2))
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             d_writeLoc_1842 (coe v0) (coe v4) (coe v3)
             (coe
                C_SV'45'Lit_74 (coe v1)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v2))
      _ -> coe v4
-- Once.CCC.Machine.SMCore.AbstractExec.PlainWord
d_PlainWord_4424 a0 a1 = ()
data T_PlainWord_4424 = C_pw'45'lit_4432 | C_pw'45'tag_4436
-- Once.CCC.Machine.SMCore.AbstractExec.zeros-keeps
d_zeros'45'keeps_4452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 -> ()) ->
  (T_LocState_1042 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4424 -> AgdaAny -> AgdaAny) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> AgdaAny -> AgdaAny
d_zeros'45'keeps_4452 v0 ~v1 v2 v3 v4 v5 v6
  = du_zeros'45'keeps_4452 v0 v2 v3 v4 v5 v6
du_zeros'45'keeps_4452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4424 -> AgdaAny -> AgdaAny) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> AgdaAny -> AgdaAny
du_zeros'45'keeps_4452 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      0 -> coe v5
      _ -> let v6 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_zeros'45'keeps_4452 (coe v0) (coe v1) (coe v6)
                (coe du_sucLoc_80 (coe v3))
                (coe
                   d_writeLoc_1842 (coe v0) (coe v4) (coe v3)
                   (coe
                      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26)
                      (coe (0 :: Integer))))
                (coe
                   v1 v4 v3
                   (coe
                      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer)))
                   (coe C_pw'45'lit_4432) v5))
-- Once.CCC.Machine.SMCore.AbstractExec.writeTyped-keeps
d_writeTyped'45'keeps_4492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 -> ()) ->
  (T_LocState_1042 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4424 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> AgdaAny -> AgdaAny
d_writeTyped'45'keeps_4492 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_writeTyped'45'keeps_4492 v0 v2 v3 v4 v5 v6 v7
du_writeTyped'45'keeps_4492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4424 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1042 -> AgdaAny -> AgdaAny
du_writeTyped'45'keeps_4492 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      MAlonzo.Code.Once.Spec.Type.C_var_16 v7 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_writeTyped'45'keeps_4492 (coe v0) (coe v1) (coe v8) (coe v10)
                    (coe du_offsetLoc_90 (coe v4) (coe du_tsize_4304 (coe v7)))
                    (coe
                       d_writeTyped_4370 (coe v0) (coe v7) (coe v9) (coe v4) (coe v5))
                    (coe
                       du_writeTyped'45'keeps_4492 (coe v0) (coe v1) (coe v7) (coe v9)
                       (coe v4) (coe v5) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
               -> coe
                    du_zeros'45'keeps_4452 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4304 (coe v7)) (coe du_tsize_4304 (coe v8)))
                       (coe du_tsize_4304 (coe v7)))
                    (coe
                       du_offsetLoc_90 (coe v4)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4304 (coe v7))))
                    (coe
                       d_writeTyped_4370 (coe v0) (coe v7) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1842 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer)))))
                    (coe
                       du_writeTyped'45'keeps_4492 (coe v0) (coe v1) (coe v7) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1842 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer))))
                       (coe
                          v1 v5 v4 (coe C_SV'45'Tag_70 (coe (0 :: Integer)))
                          (coe C_pw'45'tag_4436) v6))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
               -> coe
                    du_zeros'45'keeps_4452 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4304 (coe v7)) (coe du_tsize_4304 (coe v8)))
                       (coe du_tsize_4304 (coe v8)))
                    (coe
                       du_offsetLoc_90 (coe v4)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4304 (coe v8))))
                    (coe
                       d_writeTyped_4370 (coe v0) (coe v8) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1842 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer)))))
                    (coe
                       du_writeTyped'45'keeps_4492 (coe v0) (coe v1) (coe v8) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1842 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer))))
                       (coe
                          v1 v5 v4 (coe C_SV'45'Tag_70 (coe (1 :: Integer)))
                          (coe C_pw'45'tag_4436) v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v7 v8 v9
        -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v7 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v7 v8 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe
             v1 v5 v4
             (coe
                C_SV'45'Lit_74 (coe v2)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v3))
             (coe C_pw'45'lit_4432) v6
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             v1 v5 v4
             (coe
                C_SV'45'Lit_74 (coe v2)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v3))
             (coe C_pw'45'lit_4432) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.structured-pure-sigop-output
d_structured'45'pure'45'sigop'45'output_4644 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> T_StoredValue_64
d_structured'45'pure'45'sigop'45'output_4644 ~v0 ~v1 ~v2 ~v3 v4
  = du_structured'45'pure'45'sigop'45'output_4644 v4
du_structured'45'pure'45'sigop'45'output_4644 ::
  T_LocState_1042 -> T_StoredValue_64
du_structured'45'pure'45'sigop'45'output_4644 v0
  = coe du_readReg_172 (coe d_regs_1062 (coe v0)) (coe C_Output_58)
-- Once.CCC.Machine.SMCore.AbstractExec.decode-at
d_decode'45'at_4652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  T_StoredValue_64 -> T_LocState_1042 -> Maybe AgdaAny
d_decode'45'at_4652 ~v0 v1 v2 v3 v4
  = du_decode'45'at_4652 v1 v2 v3 v4
du_decode'45'at_4652 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  T_StoredValue_64 -> T_LocState_1042 -> Maybe AgdaAny
du_decode'45'at_4652 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
           -> case coe v2 of
                C_SV'45'Lit_74 v5 v6 v7
                  -> case coe v6 of
                       MAlonzo.Code.Once.Type.C_fits'45'int_26
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
           -> case coe v2 of
                C_SV'45'Lit_74 v5 v6 v7
                  -> case coe v6 of
                       MAlonzo.Code.Once.Type.C_fits'45'float_28
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v9 v10
                  -> case coe v2 of
                       C_SV'45'Ptr_68 v11
                         -> coe du_readTyped_4316 (coe v0) (coe v11) (coe v3)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v9 v10
                  -> case coe v2 of
                       C_SV'45'Ptr_68 v11
                         -> coe du_readTyped_4316 (coe v0) (coe v11) (coe v3)
                       _ -> coe v4
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.events-at-arg
d_events'45'at'45'arg_4674 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_events'45'at'45'arg_4674 ~v0 v1 ~v2 v3 v4
  = du_events'45'at'45'arg_4674 v1 v3 v4
du_events'45'at'45'arg_4674 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_events'45'at'45'arg_4674 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.IR.Semantics.Event.C_mk'45'event_76
                (MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v1)) v0 v3)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.machine-events
d_machine'45'events_4688 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_machine'45'events_4688 ~v0 v1 ~v2 v3 v4
  = du_machine'45'events_4688 v1 v3 v4
du_machine'45'events_4688 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_machine'45'events_4688 v0 v1 v2
  = coe
      du_events'45'at'45'arg_4674 (coe v0) (coe v1)
      (coe
         du_decode'45'at_4652 (coe v0)
         (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v1))
         (coe du_readReg_172 (coe d_regs_1062 (coe v2)) (coe C_Input1_56))
         (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-ans-at
d_call'45'sigop'45'ans'45'at_4700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Maybe AgdaAny -> T_StoredValue_64
d_call'45'sigop'45'ans'45'at_4700 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_SV'45'Lit_74 (coe v2) (coe v5)
             (coe
                MAlonzo.Code.Once.IR.Semantics.Boundary.du_atTarget_62
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230 (coe v0))
                (coe v2)
                (coe
                   MAlonzo.Code.Once.IR.Semantics.Trace.d_answer_208
                   (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_176 (coe v0))
                   (d_ev'45'log_1070 (coe v4))
                   (coe
                      MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
                      (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)) (coe v1)
                      (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3)) (coe v2))
                   v6 v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_unit'45'storedvalue_4176
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-ans
d_call'45'sigop'45'ans_4730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  T_StoredValue_64
d_call'45'sigop'45'ans_4730 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           d_call'45'sigop'45'ans'45'at_4700 (coe v0) (coe v1) (coe v2)
                           (coe v3) (coe v4) (coe v5) (coe v9)
                           (coe
                              du_decode'45'at_4652 (coe v1)
                              (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3))
                              (coe du_readReg_172 (coe d_regs_1062 (coe v4)) (coe C_Input1_56))
                              (coe v4))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe seq (coe v8) (coe du_unit'45'storedvalue_4176)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-dec
d_call'45'sigop'45'dec_4752 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_call'45'sigop'45'dec_4752 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.Contract.d__'8712'K'63'__106
      (MAlonzo.Code.Once.IR.Semantics.Trace.d_callKey_180
         (coe
            MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
            (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)) (coe v1)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3)) (coe v2)))
      (MAlonzo.Code.Once.IR.Semantics.Trace.d_calls_196
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_176 (coe v0)))
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-val
d_call'45'sigop'45'val_4764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 -> T_StoredValue_64
d_call'45'sigop'45'val_4764 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_call'45'sigop'45'ans_4730 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v6)
             (coe
                d_call'45'sigop'45'dec_4752 (coe v0) (coe v1) (coe v2) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_readReg_172 (coe d_regs_1062 (coe v4)) (coe C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-output
d_call'45'sigop'45'output_4780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> T_StoredValue_64
d_call'45'sigop'45'output_4780 v0 v1 v2 v3 v4
  = coe
      d_call'45'sigop'45'val_4764 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4)
      (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-output
d_pure'45'sigop'45'output_4792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> T_StoredValue_64
d_pure'45'sigop'45'output_4792 v0 v1 v2 v3 v4
  = coe
      d_pure'45'sigop'45'out'45'aux_4822 (coe v0) (coe v1) (coe v2)
      (coe v3) (coe v4)
      (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v2))
      (coe
         du_sv'45'as'45'loc_2392
         (coe du_readReg_172 (coe d_regs_1062 (coe v4)) (coe C_Input1_56)))
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-out-val
d_pure'45'sigop'45'out'45'val_4798 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe AgdaAny -> T_StoredValue_64
d_pure'45'sigop'45'out'45'val_4798 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_res'45'sv_4802 (coe v2) (coe v4)
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_226 (coe v0)) v3
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                   (coe v0))
                v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_unit'45'storedvalue_4176
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.res-sv
d_res'45'sv_4802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
d_res'45'sv_4802 ~v0 v1 v2 v3 = du_res'45'sv_4802 v1 v2 v3
du_res'45'sv_4802 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
du_res'45'sv_4802 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe du_unit'45'storedvalue_4176
      MAlonzo.Code.Once.Res.C_returns_12 v3
        -> coe C_SV'45'Lit_74 (coe v0) (coe v1) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-out-aux
d_pure'45'sigop'45'out'45'aux_4822 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64
d_pure'45'sigop'45'out'45'aux_4822 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> coe
                    d_pure'45'sigop'45'out'45'val_4798 (coe v0) (coe v1) (coe v2)
                    (coe v3) (coe v7)
                    (coe du_readTyped_4316 (coe v1) (coe v8) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    d_pure'45'sigop'45'out'45'val_4798 (coe v0) (coe v1) (coe v2)
                    (coe v3) (coe v7)
                    (coe
                       du_readReg'45'typed_4250 (coe v1)
                       (coe du_readReg_172 (coe d_regs_1062 (coe v4)) (coe C_Input1_56)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_structured'45'pure'45'sigop'45'output_4644 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-output-of
d_exec'45'sigop'45'output'45'of_4858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> T_StoredValue_64
d_exec'45'sigop'45'output'45'of_4858 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             d_pure'45'sigop'45'output_4792 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe du_unit'45'storedvalue_4176
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe du_unit'45'storedvalue_4176
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             d_call'45'sigop'45'output_4780 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-events-of
d_sigop'45'events'45'of_4872 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_sigop'45'events'45'of_4872 ~v0 v1 ~v2 v3 v4 v5
  = du_sigop'45'events'45'of_4872 v1 v3 v4 v5
du_sigop'45'events'45'of_4872 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_sigop'45'events'45'of_4872 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe du_machine'45'events_4688 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe du_machine'45'events_4688 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe du_machine'45'events_4688 (coe v0) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-events
d_sigop'45'events_4890 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_sigop'45'events_4890 ~v0 v1 ~v2 v3 v4
  = du_sigop'45'events_4890 v1 v3 v4
du_sigop'45'events_4890 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_sigop'45'events_4890 v0 v1 v2
  = coe
      du_sigop'45'events'45'of_4872 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-output
d_exec'45'sigop'45'output_4900 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> T_StoredValue_64
d_exec'45'sigop'45'output_4900 v0 v1 v2 v3 v4
  = coe
      d_exec'45'sigop'45'output'45'of_4858 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v3)) (coe v3)
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.unread?
d_unread'63'_4908 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> Maybe AgdaAny -> Bool
d_unread'63'_4908 ~v0 ~v1 v2 = du_unread'63'_4908 v2
du_unread'63'_4908 :: Maybe AgdaAny -> Bool
du_unread'63'_4908 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-faults-of
d_exec'45'sigop'45'faults'45'of_4914 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
d_exec'45'sigop'45'faults'45'of_4914 ~v0 v1 ~v2 v3 v4 v5
  = du_exec'45'sigop'45'faults'45'of_4914 v1 v3 v4 v5
du_exec'45'sigop'45'faults'45'of_4914 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
du_exec'45'sigop'45'faults'45'of_4914 v0 v1 v2 v3
  = coe
      seq (coe v1)
      (coe
         du_unread'63'_4908
         (coe
            du_decode'45'at_4652 (coe v0)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v2))
            (coe du_readReg_172 (coe d_regs_1062 (coe v3)) (coe C_Input1_56))
            (coe v3)))
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-faults
d_exec'45'sigop'45'faults_4936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
d_exec'45'sigop'45'faults_4936 ~v0 v1 ~v2 v3 v4
  = du_exec'45'sigop'45'faults_4936 v1 v3 v4
du_exec'45'sigop'45'faults_4936 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
du_exec'45'sigop'45'faults_4936 v0 v1 v2
  = coe
      du_exec'45'sigop'45'faults'45'of_4914 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-halts-of
d_exec'45'sigop'45'halts'45'of_4946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
d_exec'45'sigop'45'halts'45'of_4946 ~v0 v1 ~v2 v3 v4 v5
  = du_exec'45'sigop'45'halts'45'of_4946 v1 v3 v4 v5
du_exec'45'sigop'45'halts'45'of_4946 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
du_exec'45'sigop'45'halts'45'of_4946 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             du_exec'45'sigop'45'faults'45'of_4914 (coe v0) (coe v1) (coe v2)
             (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe
             du_exec'45'sigop'45'faults'45'of_4914 (coe v0)
             (coe MAlonzo.Code.Once.SigOp.Info.C_Emits_64) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             du_exec'45'sigop'45'faults'45'of_4914 (coe v0) (coe v1) (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-halts
d_exec'45'sigop'45'halts_4966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
d_exec'45'sigop'45'halts_4966 ~v0 v1 ~v2 v3 v4
  = du_exec'45'sigop'45'halts_4966 v1 v3 v4
du_exec'45'sigop'45'halts_4966 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
du_exec'45'sigop'45'halts_4966 v0 v1 v2
  = coe
      du_exec'45'sigop'45'halts'45'of_4946 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.res-just
d_res'45'just_4974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> MAlonzo.Code.Once.Res.T_Res_6 -> Maybe AgdaAny
d_res'45'just_4974 ~v0 ~v1 v2 = du_res'45'just_4974 v2
du_res'45'just_4974 ::
  MAlonzo.Code.Once.Res.T_Res_6 -> Maybe AgdaAny
du_res'45'just_4974 v0
  = case coe v0 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.Res.C_returns_12 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-ans-at
d_call'45'ans'45'at_4984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe AgdaAny -> Maybe AgdaAny
d_call'45'ans'45'at_4984 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe
                                     MAlonzo.Code.Once.IR.Semantics.Boundary.du_atTarget_62
                                     (coe
                                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                                        (coe v0))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.IR.Semantics.Trace.d_answer_208
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_176
                                           (coe v0))
                                        (d_ev'45'log_1070 (coe v4))
                                        (coe
                                           MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
                                           (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3))
                                           (coe v1)
                                           (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3))
                                           (coe v2))
                                        v9 v10))
                           MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v8) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.pure-ans-at
d_pure'45'ans'45'at_5012 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny -> Maybe AgdaAny
d_pure'45'ans'45'at_5012 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_res'45'just_4974
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_226 (coe v0)) v3
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                   (coe v0))
                v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-answer-of
d_sigop'45'answer'45'of_5024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Maybe AgdaAny
d_sigop'45'answer'45'of_5024 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             d_pure'45'ans'45'at_5012 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_decode'45'at_4652 (coe v1)
                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4))
                (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe C_Input1_56))
                (coe v5))
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             d_call'45'ans'45'at_4984 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
             (coe
                d_call'45'sigop'45'dec_4752 (coe v0) (coe v1) (coe v2) (coe v4))
             (coe
                du_decode'45'at_4652 (coe v1)
                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4))
                (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe C_Input1_56))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-answer
d_sigop'45'answer_5038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Maybe AgdaAny
d_sigop'45'answer_5038 v0 v1 v2 v3 v4
  = coe
      d_sigop'45'answer'45'of_5024 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v3)) (coe v3)
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-at
d_sigop'45'store'45'at_5046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> T_LocState_1042 -> T_LocState_1042
d_sigop'45'store'45'at_5046 v0 v1 v2 v3 v4 v5
  = if coe v2
      then case coe v3 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                      -> coe
                           d_writeTyped_4370 (coe v0) (coe v1) (coe v7) (coe v6) (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v5
-- Once.CCC.Machine.SMCore.AbstractExec.arg-words
d_arg'45'words_5066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Integer
d_arg'45'words_5066 ~v0 v1 v2 = du_arg'45'words_5066 v1 v2
du_arg'45'words_5066 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Integer
du_arg'45'words_5066 v0 v1
  = let v2 = 0 :: Integer in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
                  -> coe du_tsize_4304 (coe v0)
                _ -> coe v2
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
                  -> coe du_tsize_4304 (coe v0)
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.ans-words
d_ans'45'words_5072 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
d_ans'45'words_5072 ~v0 v1 = du_ans'45'words_5072 v1
du_ans'45'words_5072 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
du_ans'45'words_5072 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_in'45'memory'63'_3934 (coe v0)) (coe du_tsize_4304 (coe v0))
      (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.ans-had
d_ans'45'had_5078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> Bool
d_ans'45'had_5078 ~v0 ~v1 v2 v3 v4 = du_ans'45'had_5078 v2 v3 v4
du_ans'45'had_5078 ::
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> Bool
du_ans'45'had_5078 v0 v1 v2
  = if coe v0
      then case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4 -> coe v0
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.CCC.Machine.SMCore.AbstractExec.ans-had-reg
d_ans'45'had'45'reg_5088 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ans'45'had'45'reg_5088 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.ans-had-just
d_ans'45'had'45'just_5098 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ans'45'had'45'just_5098 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-regs-ok
d_sigop'45'regs'45'ok_5100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LocState_1042 -> Bool
d_sigop'45'regs'45'ok_5100 ~v0 v1 v2
  = du_sigop'45'regs'45'ok_5100 v1 v2
du_sigop'45'regs'45'ok_5100 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LocState_1042 -> Bool
du_sigop'45'regs'45'ok_5100 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_reg'45'ok_202 (coe d_regs_1062 (coe v1)) (coe C_Input1_56))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe d_in'45'memory'63'_3934 (coe v0)))
         (coe
            du_reg'45'ok_202 (coe d_regs_1062 (coe v1)) (coe C_Output_58)))
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-gate
d_sigop'45'gate_5110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> Bool
d_sigop'45'gate_5110 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_sigop'45'regs'45'ok_5100 (coe v2) (coe v5))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_range'45'ok_2790 (coe v0)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe d_current'45'frame_1554 (coe v3))
                  (coe d_frame'45'slots_1558 (coe v3)))
               (coe d_saved'45'frames_1556 (coe v3)))
            (coe
               du_arg'45'words_5066 (coe v1)
               (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4)))
            (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe C_Input1_56)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               d_ans'45'ok_2818 (coe v0)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe d_current'45'frame_1554 (coe v3))
                     (coe d_frame'45'slots_1558 (coe v3)))
                  (coe d_saved'45'frames_1556 (coe v3)))
               (coe du_ans'45'words_5072 (coe v2))
               (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe C_Output_58)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                  (coe
                     MAlonzo.Code.Data.Bool.Base.d_not_22
                     (coe d_in'45'memory'63'_3934 (coe v2)))
                  (coe
                     d_after'45'arg_2852 (coe v0)
                     (coe
                        du_arg'45'words_5066 (coe v1)
                        (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4)))
                     (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe C_Input1_56))
                     (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe C_Output_58))))
               (coe
                  du_ans'45'had_5078 (coe d_in'45'memory'63'_3934 (coe v2))
                  (coe
                     du_sv'45'as'45'loc_2392
                     (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe C_Output_58)))
                  (coe
                     d_sigop'45'answer_5038 (coe v0) (coe v1) (coe v2) (coe v4)
                     (coe v5))))))
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store
d_sigop'45'store_5126 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> T_LocState_1042
d_sigop'45'store_5126 v0 v1 v2 v3 v4
  = coe
      d_sigop'45'store'45'at_5046 (coe v0) (coe v2)
      (coe d_in'45'memory'63'_3934 (coe v2))
      (coe
         du_sv'45'as'45'loc_2392
         (coe du_readReg_172 (coe d_regs_1062 (coe v4)) (coe C_Output_58)))
      (coe
         d_sigop'45'answer_5038 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe v4))
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-keeps
d_sigop'45'store'45'keeps_5150 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 -> ()) ->
  (T_LocState_1042 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4424 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> AgdaAny -> AgdaAny
d_sigop'45'store'45'keeps_5150 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_sigop'45'store'45'keeps_5150 v0 v2 v3 v4 v5 v6 v7
du_sigop'45'store'45'keeps_5150 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4424 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 -> AgdaAny -> AgdaAny
du_sigop'45'store'45'keeps_5150 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_go_5174 (coe v0) (coe v1) (coe v3) (coe v5) (coe v6)
      (coe d_in'45'memory'63'_3934 (coe v3))
      (coe
         du_sv'45'as'45'loc_2392
         (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe C_Output_58)))
      (coe
         d_sigop'45'answer_5038 (coe v0) (coe v2) (coe v3) (coe v4)
         (coe v5))
-- Once.CCC.Machine.SMCore.AbstractExec._.go
d_go_5174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 -> ()) ->
  (T_LocState_1042 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4424 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  AgdaAny ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> AgdaAny
d_go_5174 v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_go_5174 v0 v2 v4 v6 v7 v8 v9 v10
du_go_5174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4424 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LocState_1042 ->
  AgdaAny ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> AgdaAny
du_go_5174 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v5
      then case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
                      -> coe
                           du_writeTyped'45'keeps_4492 (coe v0) (coe v1) (coe v2) (coe v9)
                           (coe v8) (coe v3) (coe v4)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v4
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-id
d_sigop'45'store'45'id_5190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'store'45'id_5190 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.go
d_go_5206 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1042 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_5206 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.lit-value
d_lit'45'value_5212 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 -> AgdaAny -> AgdaAny
d_lit'45'value_5212 v0 ~v1 v2 v3 = du_lit'45'value_5212 v0 v2 v3
du_lit'45'value_5212 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 -> AgdaAny -> AgdaAny
du_lit'45'value_5212 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.Type.C_fits'45'int_26
        -> coe
             MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
             (coe
                mulInt (coe (8 :: Integer))
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_frame'45'word_138 (coe v0)))
             (coe v2)
      MAlonzo.Code.Once.Type.C_fits'45'float_28
        -> coe
             MAlonzo.Code.Once.Float.Word.d_round_58
             (coe
                MAlonzo.Code.Once.CCC.FrameSemantics.d_float'45'format_174
                (coe v0))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.heapRefOf
d_heapRefOf_5218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Maybe Integer
d_heapRefOf_5218 ~v0 v1 = du_heapRefOf_5218 v1
du_heapRefOf_5218 :: T_StoredValue_64 -> Maybe Integer
du_heapRefOf_5218 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         C_SV'45'Ptr_68 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v3
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                          (coe
                             MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v3)))
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeAtMem
d_freeAtMem_5222 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_freeAtMem_5222 ~v0 v1 v2 = du_freeAtMem_5222 v1 v2
du_freeAtMem_5222 ::
  Maybe Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_freeAtMem_5222 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_clearBlock_1816 (coe v1) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeAtMark
d_freeAtMark_5230 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> (Integer -> Bool) -> Integer -> Bool
d_freeAtMark_5230 ~v0 v1 v2 v3 = du_freeAtMark_5230 v1 v2 v3
du_freeAtMark_5230 ::
  Maybe Integer -> (Integer -> Bool) -> Integer -> Bool
du_freeAtMark_5230 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe eqInt (coe v2) (coe v3)) (coe v1 v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem
d_freeMem_5242 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_freeMem_5242 ~v0 v1 v2 = du_freeMem_5242 v1 v2
du_freeMem_5242 ::
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_freeMem_5242 v0 v1
  = coe du_freeAtMem_5222 (coe du_heapRefOf_5218 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeMark
d_freeMark_5248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> (Integer -> Bool) -> Integer -> Bool
d_freeMark_5248 ~v0 v1 v2 = du_freeMark_5248 v1 v2
du_freeMark_5248 ::
  T_StoredValue_64 -> (Integer -> Bool) -> Integer -> Bool
du_freeMark_5248 v0 v1
  = coe du_freeAtMark_5230 (coe du_heapRefOf_5218 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-keeps
d_freeMem'45'keeps_5262 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_freeMem'45'keeps_5262 ~v0 ~v1 v2 ~v3 v4 v5 v6
  = du_freeMem'45'keeps_5262 v2 v4 v5 v6
du_freeMem'45'keeps_5262 ::
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> AgdaAny
du_freeMem'45'keeps_5262 v0 v1 v2 v3
  = coe
      du_at_5290 (coe v1) (coe v2) (coe v3)
      (coe du_heapRefOf_5218 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.clear
d_clear_5286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> AgdaAny
d_clear_5286 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9
  = du_clear_5286 v5 v6 v9
du_clear_5286 ::
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> AgdaAny
du_clear_5286 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe seq (coe v4) (coe v0)
             else coe seq (coe v4) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5290 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> Maybe Integer -> AgdaAny
d_at_5290 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 = du_at_5290 v4 v5 v6 v7
du_at_5290 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> Maybe Integer -> AgdaAny
du_at_5290 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             du_clear_5286 (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
                (coe
                   MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                   (coe
                      MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v0)))
                (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-just
d_freeMem'45'just_5302 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'just_5302 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.clear-no
d_clear'45'no_5324 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'no_5324 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.≡ᵇ-false
d_'8801''7495''45'false_5334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'8801''7495''45'false_5334 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.∨-false
d_'8744''45'false_5346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'false_5346 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-miss
d_freeMem'45'miss_5356 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'miss_5356 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-unmarked
d_freeMem'45'unmarked_5376 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'unmarked_5376 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5394 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_5394 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMark-mono
d_freeMark'45'mono_5406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMark'45'mono_5406 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.∨-true
d_'8744''45'true_5424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'true_5424 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5430 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_5430 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeBlock
d_freeBlock_5434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_freeBlock_5434 ~v0 v1 v2 v3 = du_freeBlock_5434 v1 v2 v3
du_freeBlock_5434 ::
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_freeBlock_5434 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         C_mkLocState_1078 (coe d_regs_1062 (coe v1))
         (coe d_stackMem_1064 (coe v1))
         (coe du_freeMem_5242 (coe v0) (coe d_heapMem_1066 (coe v1)))
         (coe d_halted_1068 (coe v1)) (coe d_ev'45'log_1070 (coe v1))
         (coe d_left_1072 (coe v1)) (coe d_faulted_1074 (coe v1))
         (coe d_rdead_1076 (coe v1)))
      (coe
         C_mkAllocState_1568 (coe d_current'45'frame_1554 (coe v2))
         (coe d_saved'45'frames_1556 (coe v2))
         (coe d_frame'45'slots_1558 (coe v2))
         (coe d_next'45'slot_1560 (coe v2))
         (coe d_next'45'heap'45'ref_1562 (coe v2))
         (coe d_block'45'size_1564 (coe v2))
         (coe du_freeMark_5248 (coe v0) (coe d_freed_1566 (coe v2))))
-- Once.CCC.Machine.SMCore.AbstractExec.baseAt
d_baseAt_5442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_StoredValue_64 ->
  (Integer -> Integer) -> (Integer -> Bool) -> Bool
d_baseAt_5442 ~v0 v1 v2 v3 v4 = du_baseAt_5442 v1 v2 v3 v4
du_baseAt_5442 ::
  Integer ->
  T_StoredValue_64 ->
  (Integer -> Integer) -> (Integer -> Bool) -> Bool
du_baseAt_5442 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         C_SV'45'Ptr_68 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          eqInt
                          (coe
                             MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'offset_46 (coe v6))
                          (coe (0 :: Integer)))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             eqInt
                             (coe
                                v2
                                (MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                                   (coe
                                      MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44
                                      (coe v6))))
                             (coe v0))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe ltInt (coe (0 :: Integer)) (coe v0))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d_not_22
                                (coe
                                   v3
                                   (MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                                      (coe
                                         MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44
                                         (coe v6)))))))
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.baseOk
d_baseOk_5458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_AllocState_1424 -> Bool
d_baseOk_5458 ~v0 v1 v2 v3 = du_baseOk_5458 v1 v2 v3
du_baseOk_5458 ::
  Integer -> T_StoredValue_64 -> T_AllocState_1424 -> Bool
du_baseOk_5458 v0 v1 v2
  = coe
      du_baseAt_5442 (coe v0) (coe v1)
      (coe d_block'45'size_1564 (coe v2)) (coe d_freed_1566 (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.baseOk-alloc
d_baseOk'45'alloc_5474 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_StoredValue_64 ->
  T_AllocState_1424 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_baseOk'45'alloc_5474 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.sameBlock
d_sameBlock_5490 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> Maybe Integer -> Bool
d_sameBlock_5490 ~v0 v1 v2 = du_sameBlock_5490 v1 v2
du_sameBlock_5490 :: Maybe Integer -> Maybe Integer -> Bool
du_sameBlock_5490 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe eqInt (coe v2) (coe v3)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.linkOf
d_linkOf_5498 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_LocState_1042 -> Maybe T_StoredValue_64
d_linkOf_5498 ~v0 v1 v2 = du_linkOf_5498 v1 v2
du_linkOf_5498 ::
  T_StoredValue_64 -> T_LocState_1042 -> Maybe T_StoredValue_64
du_linkOf_5498 v0 v1
  = coe
      du_linkAt_5508 (coe v1) (coe du_sv'45'as'45'loc_2392 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.linkAt
d_linkAt_5508 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_linkAt_5508 ~v0 ~v1 v2 v3 = du_linkAt_5508 v2 v3
du_linkAt_5508 ::
  T_LocState_1042 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_linkAt_5508 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             du_readLoc_1644 (coe v0)
             (coe du_offsetLoc_90 (coe v2) (coe d_free'45'link_3718))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.chainFault
d_chainFault_5512 ::
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainFault_5512 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         C_mkLocState_1078 (coe d_regs_1062 (coe v0))
         (coe d_stackMem_1064 (coe v0)) (coe d_heapMem_1066 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe d_ev'45'log_1070 (coe v0)) (coe d_left_1072 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe d_rdead_1076 (coe v0)))
      (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.chainFree
d_chainFree_5518 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainFree_5518 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_1078 (coe d_regs_1062 (coe v5))
                (coe d_stackMem_1064 (coe v5)) (coe d_heapMem_1066 (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_ev'45'log_1070 (coe v5)) (coe d_left_1072 (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_rdead_1076 (coe v5)))
             (coe v6)
      _ -> let v7 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_chainStep_5520 (coe v0) (coe v1) (coe v7) (coe v3) (coe v4)
                (coe du_baseOk_5458 (coe v1) (coe v3) (coe v6))
                (coe
                   du_sameBlock_5490 (coe du_heapRefOf_5218 (coe v3))
                   (coe du_heapRefOf_5218 (coe v4)))
                (coe du_linkOf_5498 (coe v3) (coe v5)) (coe v5) (coe v6))
-- Once.CCC.Machine.SMCore.AbstractExec.chainStep
d_chainStep_5520 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainStep_5520 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = if coe v5
      then if coe v6
             then coe du_freeBlock_5434 (coe v3) (coe v8) (coe v9)
             else (case coe v7 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                       -> coe
                            d_chainOn_5522 (coe v0) (coe v1) (coe v2) (coe v10) (coe v4)
                            (coe du_freeBlock_5434 (coe v3) (coe v8) (coe v9))
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe
                               C_mkLocState_1078 (coe d_regs_1062 (coe v8))
                               (coe d_stackMem_1064 (coe v8)) (coe d_heapMem_1066 (coe v8))
                               (coe v5) (coe d_ev'45'log_1070 (coe v8)) (coe d_left_1072 (coe v8))
                               (coe v5) (coe d_rdead_1076 (coe v8)))
                            (coe v9)
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_1078 (coe d_regs_1062 (coe v8))
                (coe d_stackMem_1064 (coe v8)) (coe d_heapMem_1066 (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_ev'45'log_1070 (coe v8)) (coe d_left_1072 (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_rdead_1076 (coe v8)))
             (coe v9)
-- Once.CCC.Machine.SMCore.AbstractExec.chainOn
d_chainOn_5522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainOn_5522 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             d_chainFree_5518 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v6) (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.chain-alloc
d_chain'45'alloc_5628 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chain'45'alloc_5628 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_freed_1566 (coe v6)) erased
      _ -> let v7 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_step'45'alloc_5650 (coe v0) (coe v1) (coe v7) (coe v3) (coe v4)
                (coe du_baseOk_5458 (coe v1) (coe v3) (coe v6))
                (coe
                   du_sameBlock_5490 (coe du_heapRefOf_5218 (coe v3))
                   (coe du_heapRefOf_5218 (coe v4)))
                (coe du_linkOf_5498 (coe v3) (coe v5)) (coe v5) (coe v6))
-- Once.CCC.Machine.SMCore.AbstractExec.step-alloc
d_step'45'alloc_5650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step'45'alloc_5650 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = if coe v5
      then if coe v6
             then coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_freeMark_5248 (coe v3) (coe d_freed_1566 (coe v9))) erased
             else (case coe v7 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                       -> coe
                            d_chain'45'alloc_5628 (coe v0) (coe v1) (coe v2) (coe v10) (coe v4)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe du_freeBlock_5434 (coe v3) (coe v8) (coe v9)))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_freeBlock_5434 (coe v3) (coe v8) (coe v9)))
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe d_freed_1566 (coe v9)) erased
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_freed_1566 (coe v9)) erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-ind
d_chain'45'ind_5754 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 -> T_AllocState_1424 -> ()) ->
  (T_StoredValue_64 ->
   T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny) ->
  (T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny
d_chain'45'ind_5754 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = du_chain'45'ind_5754 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10
du_chain'45'ind_5754 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_StoredValue_64 ->
   T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny) ->
  (T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny
du_chain'45'ind_5754 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v4 of
      0 -> coe v2 v7 v8 v9
      _ -> let v10 = subInt (coe v4) (coe (1 :: Integer)) in
           coe
             (coe
                du_step'45'ind_5786 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                (coe v5) (coe v6) (coe du_baseOk_5458 (coe v3) (coe v5) (coe v8))
                (coe
                   du_sameBlock_5490 (coe du_heapRefOf_5218 (coe v5))
                   (coe du_heapRefOf_5218 (coe v6)))
                (coe du_linkOf_5498 (coe v5) (coe v7)) (coe v7) (coe v8) (coe v9))
-- Once.CCC.Machine.SMCore.AbstractExec.step-ind
d_step'45'ind_5786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 -> T_AllocState_1424 -> ()) ->
  (T_StoredValue_64 ->
   T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny) ->
  (T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny
d_step'45'ind_5786 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_step'45'ind_5786 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_step'45'ind_5786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_StoredValue_64 ->
   T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny) ->
  (T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 -> T_AllocState_1424 -> AgdaAny -> AgdaAny
du_step'45'ind_5786 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = if coe v7
      then if coe v8
             then coe v1 v5 v10 v11 v12
             else (case coe v9 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                       -> coe
                            du_chain'45'ind_5754 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                            (coe v13) (coe v6)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe du_freeBlock_5434 (coe v5) (coe v10) (coe v11)))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_freeBlock_5434 (coe v5) (coe v10) (coe v11)))
                            (coe v1 v5 v10 v11 v12)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2 v10 v11 v12
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe v2 v10 v11 v12
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks
d_KeepsMarks_5916 a0 a1 = ()
data T_KeepsMarks_5916 = C_constructor_5948
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-upd
d_km'45'upd_5938 ::
  T_KeepsMarks_5916 ->
  T_AllocState_1424 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'upd_5938 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-fr
d_km'45'fr_5942 ::
  T_KeepsMarks_5916 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'fr_5942 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-size
d_km'45'size_5946 ::
  T_KeepsMarks_5916 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'size_5946 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.km-free
d_km'45'free_5958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_AllocState_1424 -> T_AllocState_1424) ->
  T_KeepsMarks_5916 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'free_5958 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-state
d_chain'45'state_5986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  (T_AllocState_1424 -> T_AllocState_1424) ->
  T_KeepsMarks_5916 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'state_5986 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-state
d_step'45'state_6008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  (T_AllocState_1424 -> T_AllocState_1424) ->
  T_KeepsMarks_5916 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'state_6008 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-keeps
d_chain'45'keeps_6130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (T_LocState_1042 -> AgdaAny) ->
  (T_LocState_1042 ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe T_StoredValue_64) ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (T_LocState_1042 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'keeps_6130 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-keeps
d_step'45'keeps_6160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (T_LocState_1042 -> AgdaAny) ->
  (T_LocState_1042 ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe T_StoredValue_64) ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (T_LocState_1042 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'keeps_6160 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-flt
d_chain'45'flt_6288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'flt_6288 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-flt
d_step'45'flt_6308 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'flt_6308 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-heap
d_chain'45'heap_6410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'heap_6410 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-halt
d_chain'45'halt_6462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'halt_6462 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.out
d_out_6482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out_6482 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._._.t≢f
d_t'8802'f_6492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'f_6492 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-alloc-upd
d_chain'45'alloc'45'upd_6526 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  (T_AllocState_1424 -> T_AllocState_1424) ->
  T_KeepsMarks_5916 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'alloc'45'upd_6526 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-alloc-upd
d_step'45'alloc'45'upd_6548 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  (T_AllocState_1424 -> T_AllocState_1424) ->
  T_KeepsMarks_5916 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'alloc'45'upd_6548 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.reg-in
d_reg'45'in_6648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> Bool
d_reg'45'in_6648 v0 v1 = coe d_regIn_1208 (coe v0) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.reg-rd
d_reg'45'rd_6652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 -> T_AbstractReg_54 -> Bool
d_reg'45'rd_6652 v0 v1 v2
  = coe d_regRd_1220 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.place-rd
d_place'45'rd_6658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Place_3660 -> T_LocState_1042 -> Bool
d_place'45'rd_6658 v0 v1 v2
  = case coe v1 of
      C_p'45'slot_3662 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_p'45'at_3664 v3 v4
        -> coe d_reg'45'rd_6652 (coe v0) (coe v2) (coe v3)
      C_p'45'rec_3666 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.src-rd
d_src'45'rd_6668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3668 -> T_LocState_1042 -> Bool
d_src'45'rd_6668 v0 v1 v2
  = case coe v1 of
      C_s'45'reg_3670 v3
        -> coe d_reg'45'rd_6652 (coe v0) (coe v2) (coe v3)
      C_s'45'word_3672 v3
        -> coe d_place'45'rd_6658 (coe v0) (coe v3) (coe v2)
      C_s'45'addr'45'slot_3674 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'addr'45'at_3676 v3 v4
        -> coe d_reg'45'rd_6652 (coe v0) (coe v2) (coe v3)
      C_s'45'tag_3678 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'const_3684 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'code_3686 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.mv-rd
d_mv'45'rd_6690 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 -> T_AbstractReg_54 -> T_AbstractReg_54 -> Bool
d_mv'45'rd_6690 v0 v1 v2 v3
  = let v4 = d_reg'45'rd_6652 (coe v0) (coe v1) (coe v2) in
    coe
      (case coe v2 of
         C_Input1_56
           -> case coe v3 of
                C_Output_58 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         C_Output_58
           -> case coe v3 of
                C_Input1_56 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.src-rd-to
d_src'45'rd'45'to_6702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3668 -> T_AbstractReg_54 -> T_LocState_1042 -> Bool
d_src'45'rd'45'to_6702 v0 v1 v2 v3
  = let v4 = d_src'45'rd_6668 (coe v0) (coe v1) (coe v3) in
    coe
      (case coe v1 of
         C_s'45'reg_3670 v5
           -> coe d_mv'45'rd_6690 (coe v0) (coe v3) (coe v5) (coe v2)
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.load-ok?
d_load'45'ok'63'_6716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3668 -> T_AbstractReg_54 -> T_LocState_1042 -> Bool
d_load'45'ok'63'_6716 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_src'45'rd'45'to_6702 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe d_reg'45'in_6648 (coe v0) (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.st-rd
d_st'45'rd_6724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1042 -> T_AbstractReg_54 -> T_Place_3660 -> Bool
d_st'45'rd_6724 v0 v1 v2 v3
  = case coe v3 of
      C_p'45'slot_3662 v4
        -> coe d_reg'45'rd_6652 (coe v0) (coe v1) (coe v2)
      C_p'45'at_3664 v4 v5
        -> coe d_reg'45'rd_6652 (coe v0) (coe v1) (coe v2)
      C_p'45'rec_3666 v4 -> coe d_reg'45'in_6648 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.store-ok?
d_store'45'ok'63'_6738 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> T_Place_3660 -> T_LocState_1042 -> Bool
d_store'45'ok'63'_6738 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_st'45'rd_6724 (coe v0) (coe v3) (coe v1) (coe v2))
      (coe d_place'45'rd_6658 (coe v0) (coe v2) (coe v3))
-- Once.CCC.Machine.SMCore.AbstractExec.reg-guard
d_reg'45'guard_6746 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> T_LocState_1042 -> T_LocState_1042 -> T_LocState_1042
d_reg'45'guard_6746 ~v0 v1 = du_reg'45'guard_6746 v1
du_reg'45'guard_6746 ::
  Bool -> T_LocState_1042 -> T_LocState_1042 -> T_LocState_1042
du_reg'45'guard_6746 v0
  = if coe v0
      then coe (\ v1 v2 -> v2)
      else coe
             (\ v1 v2 ->
                coe
                  C_mkLocState_1078 (coe d_regs_1062 (coe v1))
                  (coe d_stackMem_1064 (coe v1)) (coe d_heapMem_1066 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1070 (coe v1)) (coe d_left_1072 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1076 (coe v1)))
-- Once.CCC.Machine.SMCore.AbstractExec.load-src
d_load'45'src_6756 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3668 ->
  T_AbstractReg_54 ->
  T_LocState_1042 -> T_AllocState_1424 -> T_LocState_1042
d_load'45'src_6756 v0 v1
  = case coe v1 of
      C_s'45'reg_3670 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_1078
                  (coe du_mv'45'reg_370 (coe d_regs_1062 (coe v4)) (coe v2) (coe v3))
                  (coe d_stackMem_1064 (coe v4)) (coe d_heapMem_1066 (coe v4))
                  (coe d_halted_1068 (coe v4)) (coe d_ev'45'log_1070 (coe v4))
                  (coe d_left_1072 (coe v4)) (coe d_faulted_1074 (coe v4))
                  (coe d_rdead_1076 (coe v4)))
      C_s'45'word_3672 v2
        -> case coe v2 of
             C_p'45'slot_3662 v3
               -> coe
                    (\ v4 v5 v6 ->
                       coe
                         du_exec'45'load'45'with'45'value_2504 v4
                         (coe
                            du_readLoc_1644 (coe v5)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                               (coe d_current'45'frame_1554 (coe v6)) (coe v3)))
                         v5)
             C_p'45'at_3664 v3 v4
               -> coe
                    (\ v5 v6 v7 ->
                       coe
                         du_exec'45'load'45'at'45'resolved_2600 v4 v5
                         (d_frame'45'gate_2724
                            (coe v0) (coe v7) (coe v4)
                            (coe
                               du_sv'45'as'45'loc_2392
                               (coe du_readReg_172 (coe d_regs_1062 (coe v6)) (coe v3))))
                         v6)
             C_p'45'rec_3666 v3
               -> coe
                    (\ v4 v5 v6 ->
                       coe
                         du_rec'45'load_2546 v4 v3
                         (coe du_rec'45'gate_2718 (coe v6) (coe v3)) v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_s'45'addr'45'slot_3674 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_1078
                  (coe
                     du_writeReg_184 (d_regs_1062 (coe v4)) v3
                     (coe
                        C_SV'45'Ptr_68
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                           (coe d_current'45'frame_1554 (coe v5)) (coe v2))))
                  (coe d_stackMem_1064 (coe v4)) (coe d_heapMem_1066 (coe v4))
                  (coe d_halted_1068 (coe v4)) (coe d_ev'45'log_1070 (coe v4))
                  (coe d_left_1072 (coe v4)) (coe d_faulted_1074 (coe v4))
                  (coe d_rdead_1076 (coe v4)))
      C_s'45'addr'45'at_3676 v2 v3
        -> coe
             (\ v4 v5 v6 ->
                coe
                  du_exec'45'addr'45'at'45'resolved_2664 v4
                  (d_block'45'size_1564 (coe v6)) v3
                  (coe
                     du_heap'45'gate_2744
                     (coe
                        du_sv'45'as'45'loc_2392
                        (coe du_readReg_172 (coe d_regs_1062 (coe v5)) (coe v2))))
                  v5)
      C_s'45'tag_3678 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_1078
                  (coe
                     du_writeReg_184 (d_regs_1062 (coe v4)) v3
                     (coe C_SV'45'Tag_70 (coe v2)))
                  (coe d_stackMem_1064 (coe v4)) (coe d_heapMem_1066 (coe v4))
                  (coe d_halted_1068 (coe v4)) (coe d_ev'45'log_1070 (coe v4))
                  (coe d_left_1072 (coe v4)) (coe d_faulted_1074 (coe v4))
                  (coe d_rdead_1076 (coe v4)))
      C_s'45'const_3684 v2 v3 v4
        -> coe
             (\ v5 v6 v7 ->
                coe
                  C_mkLocState_1078
                  (coe
                     du_writeReg_184 (d_regs_1062 (coe v6)) v5
                     (coe
                        C_SV'45'Lit_74 (coe v2) (coe v3)
                        (coe du_lit'45'value_5212 (coe v0) (coe v3) (coe v4))))
                  (coe d_stackMem_1064 (coe v6)) (coe d_heapMem_1066 (coe v6))
                  (coe d_halted_1068 (coe v6)) (coe d_ev'45'log_1070 (coe v6))
                  (coe d_left_1072 (coe v6)) (coe d_faulted_1074 (coe v6))
                  (coe d_rdead_1076 (coe v6)))
      C_s'45'code_3686 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_1078
                  (coe
                     du_writeReg_184 (d_regs_1062 (coe v4)) v3
                     (coe C_SV'45'Code_76 (coe v2)))
                  (coe d_stackMem_1064 (coe v4)) (coe d_heapMem_1066 (coe v4))
                  (coe d_halted_1068 (coe v4)) (coe d_ev'45'log_1070 (coe v4))
                  (coe d_left_1072 (coe v4)) (coe d_faulted_1074 (coe v4))
                  (coe d_rdead_1076 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.store-place
d_store'45'place_6836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_Place_3660 ->
  T_LocState_1042 -> T_AllocState_1424 -> T_LocState_1042
d_store'45'place_6836 v0 v1 v2 v3 v4
  = case coe v2 of
      C_p'45'slot_3662 v5
        -> coe
             d_writeLoc_1842 (coe v0) (coe v3)
             (coe
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                (coe d_current'45'frame_1554 (coe v4)) (coe v5))
             (coe du_readReg_172 (coe d_regs_1062 (coe v3)) (coe v1))
      C_p'45'at_3664 v5 v6
        -> coe
             d_exec'45'store'45'at'45'resolved_2634 v0
             (\ v7 ->
                coe
                  MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                  (coe d_freed_1566 v4 v7) (coe (0 :: Integer))
                  (coe d_block'45'size_1564 v4 v7))
             v6
             (d_frame'45'gate_2724
                (coe v0) (coe v4) (coe v6)
                (coe
                   du_sv'45'as'45'loc_2392
                   (coe du_readReg_172 (coe d_regs_1062 (coe v3)) (coe v5))))
             (coe du_readReg_172 (coe d_regs_1062 (coe v3)) (coe v1)) v3
      C_p'45'rec_3666 v5
        -> coe
             d_rec'45'store_2588 (coe v0) (coe v5)
             (coe du_rec'45'gate_2718 (coe v4) (coe v5))
             (coe du_reg'45'ok_202 (coe d_regs_1062 (coe v3)) (coe v1))
             (coe du_readReg_172 (coe d_regs_1062 (coe v3)) (coe v1)) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-abstract
d_exec'45'abstract_6864 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3688 ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_6864 v0 v1 v2 v3
  = case coe v1 of
      C_instr'45'load_3690 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_reg'45'guard_6746
                (d_load'45'ok'63'_6716 (coe v0) (coe v4) (coe v5) (coe v2)) v2
                (coe d_load'45'src_6756 v0 v4 v5 v2 v3))
             (coe v3)
      C_instr'45'store_3692 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_reg'45'guard_6746
                (d_store'45'ok'63'_6738 (coe v0) (coe v4) (coe v5) (coe v2)) v2
                (d_store'45'place_6836
                   (coe v0) (coe v4) (coe v5) (coe v2) (coe v3)))
             (coe v3)
      C_instr'45'call'45'closure_3694
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'sigop_3700 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_1078
                (coe
                   du_sigop'45'regs_286 (coe v0) (coe v5) (coe v6)
                   (coe d_out'45'ok_154 (coe d_regs_1062 (coe v2)))
                   (coe
                      du_writeReg_184 (d_regs_1062 (coe v2)) (coe C_Output_58)
                      (d_exec'45'sigop'45'output_4900
                         (coe v0) (coe v4) (coe v5) (coe v6) (coe v2))))
                (coe
                   d_stackMem_1064
                   (coe
                      d_sigop'45'store_5126 (coe v0) (coe v4) (coe v5) (coe v6)
                      (coe v2)))
                (coe
                   d_heapMem_1066
                   (coe
                      d_sigop'45'store_5126 (coe v0) (coe v4) (coe v5) (coe v6)
                      (coe v2)))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe du_exec'45'sigop'45'halts_4966 (coe v4) (coe v6) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         d_sigop'45'gate_5110 (coe v0) (coe v4) (coe v5) (coe v3) (coe v6)
                         (coe v2))))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe d_ev'45'log_1070 (coe v2))
                   (coe du_sigop'45'events_4890 (coe v4) (coe v6) (coe v2)))
                (coe d_left_1072 (coe v2))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe du_exec'45'sigop'45'faults_4936 (coe v4) (coe v6) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe
                            d_sigop'45'gate_5110 (coe v0) (coe v4) (coe v5) (coe v3) (coe v6)
                            (coe v2)))
                      (coe d_faulted_1074 (coe v2))))
                (coe d_rdead_1076 (coe v2)))
             (coe v3)
      C_instr'45'save'45'closure'45'reg_3702
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'alloc'45'heap_3704 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_1078
                (coe
                   du_writeReg_184
                   (coe du_dropScratch_452 (coe v4) (coe d_regs_1062 (coe v2))) v4
                   (coe
                      C_SV'45'Ptr_68
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                            (coe
                               MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                               (coe d_next'45'heap'45'ref_1562 (coe v3)))))))
                (coe d_stackMem_1064 (coe v2)) (coe d_heapMem_1066 (coe v2))
                (coe d_halted_1068 (coe v2)) (coe d_ev'45'log_1070 (coe v2))
                (coe d_left_1072 (coe v2)) (coe d_faulted_1074 (coe v2))
                (coe d_rdead_1076 (coe v2)))
             (coe
                C_mkAllocState_1568 (coe d_current'45'frame_1554 (coe v3))
                (coe d_saved'45'frames_1556 (coe v3))
                (coe d_frame'45'slots_1558 (coe v3))
                (coe d_next'45'slot_1560 (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                         (coe d_next'45'heap'45'ref_1562 (coe v3)))))
                (coe
                   d_size'45'with_1412 (coe v5)
                   (coe d_next'45'heap'45'ref_1562 (coe v3))
                   (coe d_block'45'size_1564 (coe v3)))
                (coe d_freed_1566 (coe v3)))
      C_instr'45'reg'45'op_3706 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_exec'45'reg'45'op_1378 (coe v0) (coe v4) (coe v2)) (coe v3)
      C_instr'45'ctrl_3708 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'free'45'heap_3710 v4
        -> coe
             du_freeBlock_5434
             (coe du_readReg_172 (coe d_regs_1062 (coe v2)) (coe C_Input1_56))
             (coe v2) (coe v3)
      C_instr'45'room_3712 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'free'45'chain_3714 v4
        -> coe
             d_chainFree_5518 (coe v0) (coe v4)
             (coe d_next'45'heap'45'ref_1562 (coe v3))
             (coe du_readReg_172 (coe d_regs_1062 (coe v2)) (coe C_Output_58))
             (coe du_readReg_172 (coe d_regs_1062 (coe v2)) (coe C_Input1_56))
             (coe v2) (coe v3)
      C_instr'45'list_3716 v4
        -> case coe v4 of
             C_l'45'take_860 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_mkLocState_1078
                       (coe
                          du_writeReg_184 (d_regs_1062 (coe v2)) v5
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer))))
                       (coe d_stackMem_1064 (coe v2)) (coe d_heapMem_1066 (coe v2))
                       (coe d_halted_1068 (coe v2)) (coe d_ev'45'log_1070 (coe v2))
                       (coe d_left_1072 (coe v2)) (coe d_faulted_1074 (coe v2))
                       (coe d_rdead_1076 (coe v2)))
                    (coe v3)
             C_l'45'give_862 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
             C_l'45'bump_864 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_mkLocState_1078
                       (coe
                          du_writeReg_184
                          (coe du_dropScratch_452 (coe v5) (coe d_regs_1062 (coe v2))) v5
                          (coe
                             C_SV'45'Ptr_68
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                   (coe
                                      MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                                      (coe d_next'45'heap'45'ref_1562 (coe v3)))))))
                       (coe d_stackMem_1064 (coe v2)) (coe d_heapMem_1066 (coe v2))
                       (coe d_halted_1068 (coe v2)) (coe d_ev'45'log_1070 (coe v2))
                       (coe d_left_1072 (coe v2)) (coe d_faulted_1074 (coe v2))
                       (coe d_rdead_1076 (coe v2)))
                    (coe
                       C_mkAllocState_1568 (coe d_current'45'frame_1554 (coe v3))
                       (coe d_saved'45'frames_1556 (coe v3))
                       (coe d_frame'45'slots_1558 (coe v3))
                       (coe d_next'45'slot_1560 (coe v3))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                                (coe d_next'45'heap'45'ref_1562 (coe v3)))))
                       (coe
                          d_size'45'with_1412 (coe v6)
                          (coe d_next'45'heap'45'ref_1562 (coe v3))
                          (coe d_block'45'size_1564 (coe v3)))
                       (coe d_freed_1566 (coe v3)))
             C_l'45'bumpt_866 v5 v6
               -> coe
                    d_exec'45'abstract_6864 (coe v0)
                    (coe C_instr'45'list_3716 (coe C_l'45'bump_864 (coe v5) (coe v6)))
                    (coe v2) (coe v3)
             C_l'45'fits_868
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
             C_l'45'room_870 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace
d_exec'45'trace_6866 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_AbstractInstr_3688] ->
  T_LocState_1042 ->
  T_AllocState_1424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'trace_6866 v0 v1 v2 v3
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> let v6 = d_halted_1068 (coe v2) in
           coe
             (if coe v6
                then coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
                else coe
                       d_exec'45'trace_6866 (coe v0) (coe v5)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe d_exec'45'abstract_6864 (coe v0) (coe v4) (coe v2) (coe v3)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe d_exec'45'abstract_6864 (coe v0) (coe v4) (coe v2) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.load-pass
d_load'45'pass_7026 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3668 ->
  T_AbstractReg_54 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'pass_7026 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.store-pass
d_store'45'pass_7048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_Place_3660 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'pass_7048 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-true
d_guard'45'true_7068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_LocState_1042 ->
  T_LocState_1042 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'true_7068 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-fault
d_guard'45'fault_7084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_LocState_1042 ->
  T_LocState_1042 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'fault_7084 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-keeps
d_guard'45'keeps_7104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1042 -> ()) ->
  Bool ->
  T_LocState_1042 -> T_LocState_1042 -> AgdaAny -> AgdaAny -> AgdaAny
d_guard'45'keeps_7104 ~v0 ~v1 v2 ~v3 ~v4 v5 v6
  = du_guard'45'keeps_7104 v2 v5 v6
du_guard'45'keeps_7104 :: Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_guard'45'keeps_7104 v0 v1 v2 = if coe v0 then coe v2 else coe v1
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace-cons
d_exec'45'trace'45'cons_7138 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3688 ->
  [T_AbstractInstr_3688] ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'cons_7138 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace-single
d_exec'45'trace'45'single_7184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3688 ->
  T_LocState_1042 ->
  T_AllocState_1424 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'single_7184 = erased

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
  = C_mkRegs_148 T_StoredValue_64 T_StoredValue_64
                 (Integer -> T_StoredValue_64) (Integer -> Bool)
-- Once.CCC.Machine.SMCore.Registers.input1
d_input1_140 :: T_Registers_128 -> T_StoredValue_64
d_input1_140 v0
  = case coe v0 of
      C_mkRegs_148 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.output
d_output_142 :: T_Registers_128 -> T_StoredValue_64
d_output_142 v0
  = case coe v0 of
      C_mkRegs_148 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.gp
d_gp_144 :: T_Registers_128 -> Integer -> T_StoredValue_64
d_gp_144 v0
  = case coe v0 of
      C_mkRegs_148 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.gp-ok
d_gp'45'ok_146 :: T_Registers_128 -> Integer -> Bool
d_gp'45'ok_146 v0
  = case coe v0 of
      C_mkRegs_148 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.gp-upd
d_gp'45'upd_152 ::
  () ->
  Integer -> AgdaAny -> (Integer -> AgdaAny) -> Integer -> AgdaAny
d_gp'45'upd_152 ~v0 v1 v2 v3 v4 = du_gp'45'upd_152 v1 v2 v3 v4
du_gp'45'upd_152 ::
  Integer -> AgdaAny -> (Integer -> AgdaAny) -> Integer -> AgdaAny
du_gp'45'upd_152 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v3) (coe v0)) (coe v1) (coe v2 v3)
-- Once.CCC.Machine.SMCore.readReg
d_readReg_164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_AbstractReg_54 -> T_StoredValue_64
d_readReg_164 ~v0 v1 v2 = du_readReg_164 v1 v2
du_readReg_164 ::
  T_Registers_128 -> T_AbstractReg_54 -> T_StoredValue_64
du_readReg_164 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe d_input1_140 (coe v0)
      C_Output_58 -> coe d_output_142 (coe v0)
      C_Gp_60 v2 -> coe d_gp_144 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.writeReg
d_writeReg_176 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 -> T_StoredValue_64 -> T_Registers_128
d_writeReg_176 ~v0 v1 v2 = du_writeReg_176 v1 v2
du_writeReg_176 ::
  T_Registers_128 ->
  T_AbstractReg_54 -> T_StoredValue_64 -> T_Registers_128
du_writeReg_176 v0 v1
  = case coe v1 of
      C_Input1_56
        -> coe
             (\ v2 ->
                coe
                  C_mkRegs_148 (coe v2) (coe d_output_142 (coe v0))
                  (coe d_gp_144 (coe v0)) (coe d_gp'45'ok_146 (coe v0)))
      C_Output_58
        -> coe
             (\ v2 ->
                coe
                  C_mkRegs_148 (coe d_input1_140 (coe v0)) (coe v2)
                  (coe d_gp_144 (coe v0)) (coe d_gp'45'ok_146 (coe v0)))
      C_Gp_60 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkRegs_148 (coe d_input1_140 (coe v0))
                  (coe d_output_142 (coe v0))
                  (coe du_gp'45'upd_152 (coe v2) (coe v3) (coe d_gp_144 (coe v0)))
                  (coe
                     du_gp'45'upd_152 (coe v2)
                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                     (coe d_gp'45'ok_146 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.reg-ok
d_reg'45'ok_194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_AbstractReg_54 -> Bool
d_reg'45'ok_194 ~v0 v1 v2 = du_reg'45'ok_194 v1 v2
du_reg'45'ok_194 :: T_Registers_128 -> T_AbstractReg_54 -> Bool
du_reg'45'ok_194 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Output_58 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Gp_60 v2 -> coe d_gp'45'ok_146 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.clear-gp
d_clear'45'gp_206 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_Registers_128
d_clear'45'gp_206 ~v0 v1 = du_clear'45'gp_206 v1
du_clear'45'gp_206 :: T_Registers_128 -> T_Registers_128
du_clear'45'gp_206 v0
  = coe
      C_mkRegs_148 (coe d_input1_140 (coe v0))
      (coe d_output_142 (coe v0)) (coe d_gp_144 (coe v0))
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
-- Once.CCC.Machine.SMCore.≡ᵇ-refl
d_'8801''7495''45'refl_214 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'refl_214 = erased
-- Once.CCC.Machine.SMCore.≡ᵇ-ne
d_'8801''7495''45'ne_222 ::
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'ne_222 = erased
-- Once.CCC.Machine.SMCore.gp-upd-same
d_gp'45'upd'45'same_250 ::
  () ->
  Integer ->
  AgdaAny ->
  (Integer -> AgdaAny) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'upd'45'same_250 = erased
-- Once.CCC.Machine.SMCore.gp-upd-other
d_gp'45'upd'45'other_270 ::
  () ->
  Integer ->
  Integer ->
  AgdaAny ->
  (Integer -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'upd'45'other_270 = erased
-- Once.CCC.Machine.SMCore.writeReg-ok
d_writeReg'45'ok_300 ::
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
d_writeReg'45'ok_300 = erased
-- Once.CCC.Machine.SMCore.writeReg-preserves
d_writeReg'45'preserves_416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'preserves_416 = erased
-- Once.CCC.Machine.SMCore.writeReg-same
d_writeReg'45'same_490 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'same_490 = erased
-- Once.CCC.Machine.SMCore.writeReg-read
d_writeReg'45'read_516 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_writeReg'45'read_516 ~v0 ~v1 v2 v3 ~v4
  = du_writeReg'45'read_516 v2 v3
du_writeReg'45'read_516 ::
  T_AbstractReg_54 ->
  T_AbstractReg_54 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_writeReg'45'read_516 v0 v1
  = coe du_by_530 (coe d__'8799'R__120 (coe v1) (coe v0))
-- Once.CCC.Machine.SMCore._.by
d_by_530 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_by_530 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_by_530 v5
du_by_530 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_by_530 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased)
             else coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOp
d_RegOp_534 = ()
data T_RegOp_534 = C_out'45'nz_536
-- Once.CCC.Machine.SMCore.sv-nz
d_sv'45'nz_540 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_StoredValue_64
d_sv'45'nz_540 ~v0 v1 = du_sv'45'nz_540 v1
du_sv'45'nz_540 :: T_StoredValue_64 -> T_StoredValue_64
du_sv'45'nz_540 v0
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
-- Once.CCC.Machine.SMCore.LocState
d_LocState_548 a0 = ()
data T_LocState_548
  = C_mkLocState_580 T_Registers_128
                     (AgdaAny -> Integer -> Maybe T_StoredValue_64)
                     (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
                      Maybe T_StoredValue_64)
                     Bool [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58] Bool
                     Bool
-- Once.CCC.Machine.SMCore.LocState.regs
d_regs_566 :: T_LocState_548 -> T_Registers_128
d_regs_566 v0
  = case coe v0 of
      C_mkLocState_580 v1 v2 v3 v4 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.stackMem
d_stackMem_568 ::
  T_LocState_548 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_stackMem_568 v0
  = case coe v0 of
      C_mkLocState_580 v1 v2 v3 v4 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.heapMem
d_heapMem_570 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_heapMem_570 v0
  = case coe v0 of
      C_mkLocState_580 v1 v2 v3 v4 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.halted
d_halted_572 :: T_LocState_548 -> Bool
d_halted_572 v0
  = case coe v0 of
      C_mkLocState_580 v1 v2 v3 v4 v5 v6 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.ev-log
d_ev'45'log_574 ::
  T_LocState_548 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_ev'45'log_574 v0
  = case coe v0 of
      C_mkLocState_580 v1 v2 v3 v4 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.left
d_left_576 :: T_LocState_548 -> Bool
d_left_576 v0
  = case coe v0 of
      C_mkLocState_580 v1 v2 v3 v4 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.faulted
d_faulted_578 :: T_LocState_548 -> Bool
d_faulted_578 v0
  = case coe v0 of
      C_mkLocState_580 v1 v2 v3 v4 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ending
d_ending_584 ::
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ending_584 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe d_left_576 (coe v0)) (coe d_faulted_578 (coe v0))
-- Once.CCC.Machine.SMCore.setReg
d_setReg_590 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_RegOp_534 -> T_Registers_128 -> T_Registers_128
d_setReg_590 ~v0 ~v1 v2 = du_setReg_590 v2
du_setReg_590 :: T_Registers_128 -> T_Registers_128
du_setReg_590 v0
  = coe
      du_writeReg_176 v0 (coe C_Output_58)
      (coe
         du_sv'45'nz_540 (coe du_readReg_164 (coe v0) (coe C_Output_58)))
-- Once.CCC.Machine.SMCore.exec-reg-op
d_exec'45'reg'45'op_596 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_RegOp_534 -> T_LocState_548 -> T_LocState_548
d_exec'45'reg'45'op_596 ~v0 ~v1 v2 = du_exec'45'reg'45'op_596 v2
du_exec'45'reg'45'op_596 :: T_LocState_548 -> T_LocState_548
du_exec'45'reg'45'op_596 v0
  = coe
      C_mkLocState_580 (coe du_setReg_590 (coe d_regs_566 (coe v0)))
      (coe d_stackMem_568 (coe v0)) (coe d_heapMem_570 (coe v0))
      (coe d_halted_572 (coe v0)) (coe d_ev'45'log_574 (coe v0))
      (coe d_left_576 (coe v0)) (coe d_faulted_578 (coe v0))
-- Once.CCC.Machine.SMCore.AllocMode
d_AllocMode_602 = ()
data T_AllocMode_602 = C_Stack_604 | C_Heap_606
-- Once.CCC.Machine.SMCore.size-with-aux
d_size'45'with'45'aux_614 ::
  Integer ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
d_size'45'with'45'aux_614 v0 v1 ~v2 v3 v4
  = du_size'45'with'45'aux_614 v0 v1 v3 v4
du_size'45'with'45'aux_614 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
du_size'45'with'45'aux_614 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then coe seq (coe v5) (coe v0)
             else coe seq (coe v5) (coe v2 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.size-with
d_size'45'with_630 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
d_size'45'with_630 v0 v1 v2 v3
  = coe
      du_size'45'with'45'aux_614 (coe v0) (coe v3) (coe v2)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v1))
-- Once.CCC.Machine.SMCore.AllocState
d_AllocState_642 a0 = ()
data T_AllocState_642
  = C_mkAllocState_762 AgdaAny
                       [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] Integer Integer Integer
                       (Integer -> Integer) (Integer -> Bool)
-- Once.CCC.Machine.SMCore.AllocState.current-frame
d_current'45'frame_748 :: T_AllocState_642 -> AgdaAny
d_current'45'frame_748 v0
  = case coe v0 of
      C_mkAllocState_762 v1 v2 v3 v4 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.saved-frames
d_saved'45'frames_750 ::
  T_AllocState_642 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_saved'45'frames_750 v0
  = case coe v0 of
      C_mkAllocState_762 v1 v2 v3 v4 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.frame-slots
d_frame'45'slots_752 :: T_AllocState_642 -> Integer
d_frame'45'slots_752 v0
  = case coe v0 of
      C_mkAllocState_762 v1 v2 v3 v4 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.next-slot
d_next'45'slot_754 :: T_AllocState_642 -> Integer
d_next'45'slot_754 v0
  = case coe v0 of
      C_mkAllocState_762 v1 v2 v3 v4 v5 v6 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.next-heap-ref
d_next'45'heap'45'ref_756 :: T_AllocState_642 -> Integer
d_next'45'heap'45'ref_756 v0
  = case coe v0 of
      C_mkAllocState_762 v1 v2 v3 v4 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.block-size
d_block'45'size_758 :: T_AllocState_642 -> Integer -> Integer
d_block'45'size_758 v0
  = case coe v0 of
      C_mkAllocState_762 v1 v2 v3 v4 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.freed
d_freed_760 :: T_AllocState_642 -> Integer -> Bool
d_freed_760 v0
  = case coe v0 of
      C_mkAllocState_762 v1 v2 v3 v4 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.readStackLoc
d_readStackLoc_812 ::
  T_LocState_548 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_812 v0 v1 v2 = coe d_stackMem_568 v0 v1 v2
-- Once.CCC.Machine.SMCore.MemOps.readHeapLoc
d_readHeapLoc_820 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_820 v0 v1 = coe d_heapMem_570 v0 v1
-- Once.CCC.Machine.SMCore.MemOps.readLoc
d_readLoc_826 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_826 ~v0 v1 v2 = du_readLoc_826 v1 v2
du_readLoc_826 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_826 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe d_stackMem_568 v0 v2 v3
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe d_heapMem_570 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeStackMem-aux
d_writeStackMem'45'aux_846 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_846 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_writeStackMem'45'aux_846 v5 v6 v7 v8
du_writeStackMem'45'aux_846 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_846 v0 v1 v2 v3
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
d_writeStackMem_854 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_854 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_writeStackMem'45'aux_846
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__98 v0 v2 v5)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v6))
      (coe v1 v5 v6) (coe v4)
-- Once.CCC.Machine.SMCore.MemOps.clear-frame-aux
d_clear'45'frame'45'aux_876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_876 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_clear'45'frame'45'aux_876 v5 v6 v7
du_clear'45'frame'45'aux_876 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_876 v0 v1 v2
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
d_clear'45'frame_882 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_882 v0 v1 v2 v3 v4 v5
  = coe
      du_clear'45'frame'45'aux_876
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__98 v0 v2 v4)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'60''63'__3172 (coe v5)
         (coe v3))
      (coe v1 v4 v5)
-- Once.CCC.Machine.SMCore.MemOps.clear-frame-just
d_clear'45'frame'45'just_906 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_906 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeHeapMem-aux
d_writeHeapMem'45'aux_958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_958 ~v0 ~v1 ~v2 v3 v4 v5
  = du_writeHeapMem'45'aux_958 v3 v4 v5
du_writeHeapMem'45'aux_958 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_958 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             else coe seq (coe v4) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeHeapMem
d_writeHeapMem_964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_964 ~v0 v1 v2 v3 v4
  = du_writeHeapMem_964 v1 v2 v3 v4
du_writeHeapMem_964 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_964 v0 v1 v2 v3
  = coe
      du_writeHeapMem'45'aux_958
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d__'8799'HL__72 (coe v1)
         (coe v3))
      (coe v0 v3) (coe v2)
-- Once.CCC.Machine.SMCore.MemOps.clearBlock-aux
d_clearBlock'45'aux_978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_978 ~v0 ~v1 ~v2 v3 v4
  = du_clearBlock'45'aux_978 v3 v4
du_clearBlock'45'aux_978 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_978 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             else coe seq (coe v3) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.clearBlock
d_clearBlock_982 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_982 ~v0 v1 v2 v3 = du_clearBlock_982 v1 v2 v3
du_clearBlock_982 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_982 v0 v1 v2
  = coe
      du_clearBlock'45'aux_978
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
         (coe
            MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
            (coe
               MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v2)))
         (coe v1))
      (coe v0 v2)
-- Once.CCC.Machine.SMCore.MemOps.writeLocToStack
d_writeLocToStack_990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_548
d_writeLocToStack_990 v0 v1 v2 v3 v4
  = coe
      C_mkLocState_580 (coe d_regs_566 (coe v1))
      (coe
         d_writeStackMem_854 (coe v0) (coe d_stackMem_568 (coe v1)) (coe v2)
         (coe v3) (coe v4))
      (coe d_heapMem_570 (coe v1)) (coe d_halted_572 (coe v1))
      (coe d_ev'45'log_574 (coe v1)) (coe d_left_576 (coe v1))
      (coe d_faulted_578 (coe v1))
-- Once.CCC.Machine.SMCore.MemOps.writeLocToHeap
d_writeLocToHeap_1000 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_548
d_writeLocToHeap_1000 ~v0 v1 v2 v3
  = du_writeLocToHeap_1000 v1 v2 v3
du_writeLocToHeap_1000 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_548
du_writeLocToHeap_1000 v0 v1 v2
  = coe
      C_mkLocState_580 (coe d_regs_566 (coe v0))
      (coe d_stackMem_568 (coe v0))
      (coe
         du_writeHeapMem_964 (coe d_heapMem_570 (coe v0)) (coe v1) (coe v2))
      (coe d_halted_572 (coe v0)) (coe d_ev'45'log_574 (coe v0))
      (coe d_left_576 (coe v0)) (coe d_faulted_578 (coe v0))
-- Once.CCC.Machine.SMCore.MemOps.writeLoc
d_writeLoc_1008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548
d_writeLoc_1008 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
        -> coe
             d_writeLocToStack_990 (coe v0) (coe v1) (coe v4) (coe v5) (coe v3)
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
        -> case coe v3 of
             C_SV'45'Ptr_68 v5
               -> coe
                    seq (coe v5)
                    (coe du_writeLocToHeap_1000 (coe v1) (coe v4) (coe v3))
             C_SV'45'Tag_70 v5
               -> coe du_writeLocToHeap_1000 (coe v1) (coe v4) (coe v3)
             C_SV'45'Lit_74 v5 v6 v7
               -> coe du_writeLocToHeap_1000 (coe v1) (coe v4) (coe v3)
             C_SV'45'Code_76 v5
               -> coe du_writeLocToHeap_1000 (coe v1) (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-regs
d_writeLoc'45'regs_1058 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_1058 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-halted
d_writeLoc'45'halted_1096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_1096 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_1136 ::
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_1136 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_1156 ::
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_1156 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_1184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_548 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_1184 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_1216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_1216 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_1494 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_1494 = erased
-- Once.CCC.Machine.SMCore.LocSourceExt
d_LocSourceExt_1546 a0 = ()
data T_LocSourceExt_1546
  = C_Loc_1550 MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 |
    C_IndReg_1552 T_AbstractReg_54 | C_IndRegSuc_1554 T_AbstractReg_54
-- Once.CCC.Machine.SMCore.sv-as-loc
d_sv'45'as'45'loc_1558 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_sv'45'as'45'loc_1558 ~v0 v1 = du_sv'45'as'45'loc_1558 v1
du_sv'45'as'45'loc_1558 ::
  T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_sv'45'as'45'loc_1558 v0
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
d_resolveSourceExt_1564 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_LocSourceExt_1546 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_resolveSourceExt_1564 ~v0 v1 v2 = du_resolveSourceExt_1564 v1 v2
du_resolveSourceExt_1564 ::
  T_Registers_128 ->
  T_LocSourceExt_1546 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_resolveSourceExt_1564 v0 v1
  = case coe v1 of
      C_Loc_1550 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
      C_IndReg_1552 v2
        -> coe
             du_sv'45'as'45'loc_1558 (coe du_readReg_164 (coe v0) (coe v2))
      C_IndRegSuc_1554 v2
        -> let v3
                 = coe
                     du_sv'45'as'45'loc_1558 (coe du_readReg_164 (coe v0) (coe v2)) in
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
d_Instr_1594 a0 = ()
data T_Instr_1594
  = C_load_1598 T_AbstractReg_54 T_LocSourceExt_1546 |
    C_store_1600 T_LocSourceExt_1546 T_AbstractReg_54 |
    C_mov_1602 T_AbstractReg_54 T_AbstractReg_54
-- Once.CCC.Machine.SMCore.win-pick
d_win'45'pick_1606 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool -> Bool
d_win'45'pick_1606 ~v0 v1 v2 v3 = du_win'45'pick_1606 v1 v2 v3
du_win'45'pick_1606 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool -> Bool
du_win'45'pick_1606 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe MAlonzo.Code.Data.Bool.Base.d__'8744'__30 (coe v1) (coe v2))
             else coe seq (coe v4) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame
d_clear'45'frame_1622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_1622 v0 = coe d_clear'45'frame_882 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame-aux
d_clear'45'frame'45'aux_1624 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_1624 ~v0 = du_clear'45'frame'45'aux_1624
du_clear'45'frame'45'aux_1624 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_1624 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_876 v4 v5 v6
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame-just
d_clear'45'frame'45'just_1626 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_1626 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.clearBlock
d_clearBlock_1628 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_1628 ~v0 = du_clearBlock_1628
du_clearBlock_1628 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_1628 = coe du_clearBlock_982
-- Once.CCC.Machine.SMCore.ExecFinal._.clearBlock-aux
d_clearBlock'45'aux_1630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_1630 ~v0 = du_clearBlock'45'aux_1630
du_clearBlock'45'aux_1630 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_1630 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_978 v2 v3
-- Once.CCC.Machine.SMCore.ExecFinal._.readHeapLoc
d_readHeapLoc_1632 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_1632 v0 v1 = coe d_heapMem_570 v0 v1
-- Once.CCC.Machine.SMCore.ExecFinal._.readLoc
d_readLoc_1634 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_1634 ~v0 = du_readLoc_1634
du_readLoc_1634 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_1634 = coe du_readLoc_826
-- Once.CCC.Machine.SMCore.ExecFinal._.readStackLoc
d_readStackLoc_1636 ::
  T_LocState_548 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_1636 v0 v1 v2 = coe d_stackMem_568 v0 v1 v2
-- Once.CCC.Machine.SMCore.ExecFinal._.writeHeapMem
d_writeHeapMem_1638 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_1638 ~v0 = du_writeHeapMem_1638
du_writeHeapMem_1638 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_1638 = coe du_writeHeapMem_964
-- Once.CCC.Machine.SMCore.ExecFinal._.writeHeapMem-aux
d_writeHeapMem'45'aux_1640 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_1640 ~v0 = du_writeHeapMem'45'aux_1640
du_writeHeapMem'45'aux_1640 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_1640 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_958 v2 v3 v4
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc
d_writeLoc_1642 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548
d_writeLoc_1642 v0 = coe d_writeLoc_1008 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-halted
d_writeLoc'45'halted_1644 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_1644 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_1646 ::
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_1646 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_1648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_1648 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_1650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_548 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_1650 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_1652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_1652 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-regs
d_writeLoc'45'regs_1654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_1654 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_1656 ::
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_1656 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLocToHeap
d_writeLocToHeap_1658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_548
d_writeLocToHeap_1658 ~v0 = du_writeLocToHeap_1658
du_writeLocToHeap_1658 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_548
du_writeLocToHeap_1658 = coe du_writeLocToHeap_1000
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLocToStack
d_writeLocToStack_1660 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_548
d_writeLocToStack_1660 v0 = coe d_writeLocToStack_990 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeStackMem
d_writeStackMem_1662 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_1662 v0 = coe d_writeStackMem_854 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeStackMem-aux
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
d_writeStackMem'45'aux_1664 ~v0 = du_writeStackMem'45'aux_1664
du_writeStackMem'45'aux_1664 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_1664 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_846 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-with-value
d_exec'45'load'45'with'45'value_1666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'load'45'with'45'value_1666 ~v0 v1 v2
  = du_exec'45'load'45'with'45'value_1666 v1 v2
du_exec'45'load'45'with'45'value_1666 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
du_exec'45'load'45'with'45'value_1666 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_580 (coe du_writeReg_176 (d_regs_566 (coe v3)) v0 v2)
                  (coe d_stackMem_568 (coe v3)) (coe d_heapMem_570 (coe v3))
                  (coe d_halted_572 (coe v3)) (coe d_ev'45'log_574 (coe v3))
                  (coe d_left_576 (coe v3)) (coe d_faulted_578 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v2))
                  (coe d_stackMem_568 (coe v2)) (coe d_heapMem_570 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v2)) (coe d_left_576 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_1678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'load'45'via'45'resolved_1678 ~v0 v1 v2
  = du_exec'45'load'45'via'45'resolved_1678 v1 v2
du_exec'45'load'45'via'45'resolved_1678 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'load'45'via'45'resolved_1678 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  du_exec'45'load'45'with'45'value_1666 v0
                  (coe du_readLoc_826 (coe v3) (coe v2)) v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v2))
                  (coe d_stackMem_568 (coe v2)) (coe d_heapMem_570 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v2)) (coe d_left_576 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_1690 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'via'45'resolved_1690 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 -> d_writeLoc_1008 (coe v0) (coe v4) (coe v2) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v3))
                  (coe d_stackMem_568 (coe v3)) (coe d_heapMem_570 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v3)) (coe d_left_576 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_1700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'load'45'at'45'resolved_1700 ~v0 v1 v2 v3
  = du_exec'45'load'45'at'45'resolved_1700 v1 v2 v3
du_exec'45'load'45'at'45'resolved_1700 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'load'45'at'45'resolved_1700 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             (\ v4 ->
                coe
                  du_exec'45'load'45'with'45'value_1666 v1
                  (coe
                     du_readLoc_826 (coe v4) (coe du_offsetLoc_90 (coe v3) (coe v0)))
                  v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v3))
                  (coe d_stackMem_568 (coe v3)) (coe d_heapMem_570 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v3)) (coe d_left_576 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.in-block?
d_in'45'block'63'_1716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_1716 ~v0 v1 v2 = du_in'45'block'63'_1716 v1 v2
du_in'45'block'63'_1716 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_1716 v0 v1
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
d_exec'45'store'45'in'45'block_1724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'in'45'block_1724 v0 v1
  = if coe v1
      then coe
             (\ v2 v3 v4 -> d_writeLoc_1008 (coe v0) (coe v4) (coe v2) (coe v3))
      else coe
             (\ v2 v3 v4 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v4))
                  (coe d_stackMem_568 (coe v4)) (coe d_heapMem_570 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v4)) (coe d_left_576 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_1734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'at'45'resolved_1734 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             (\ v5 v6 ->
                coe
                  d_exec'45'store'45'in'45'block_1724 v0
                  (coe
                     du_in'45'block'63'_1716 (coe v1)
                     (coe du_offsetLoc_90 (coe v4) (coe v2)))
                  (coe du_offsetLoc_90 (coe v4) (coe v2)) v5 v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v4 v5 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v5))
                  (coe d_stackMem_568 (coe v5)) (coe d_heapMem_570 (coe v5))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v5)) (coe d_left_576 (coe v5))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-addr-in-block
d_exec'45'addr'45'in'45'block_1752 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'addr'45'in'45'block_1752 ~v0 v1 v2
  = du_exec'45'addr'45'in'45'block_1752 v1 v2
du_exec'45'addr'45'in'45'block_1752 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'addr'45'in'45'block_1752 v0 v1
  = if coe v1
      then coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_580
                  (coe
                     du_writeReg_176 (d_regs_566 (coe v3)) v0
                     (coe C_SV'45'Ptr_68 (coe v2)))
                  (coe d_stackMem_568 (coe v3)) (coe d_heapMem_570 (coe v3))
                  (coe d_halted_572 (coe v3)) (coe d_ev'45'log_574 (coe v3))
                  (coe d_left_576 (coe v3)) (coe d_faulted_578 (coe v3)))
      else coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v3))
                  (coe d_stackMem_568 (coe v3)) (coe d_heapMem_570 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v3)) (coe d_left_576 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
-- Once.CCC.Machine.SMCore.ExecFinal.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_1764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'addr'45'at'45'resolved_1764 ~v0 v1 v2 v3 v4
  = du_exec'45'addr'45'at'45'resolved_1764 v1 v2 v3 v4
du_exec'45'addr'45'at'45'resolved_1764 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'addr'45'at'45'resolved_1764 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             (\ v5 ->
                coe
                  du_exec'45'addr'45'in'45'block_1752 v0
                  (coe
                     du_in'45'block'63'_1716 (coe v1)
                     (coe du_offsetLoc_90 (coe v4) (coe v2)))
                  (coe du_offsetLoc_90 (coe v4) (coe v2)) v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v4 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v4))
                  (coe d_stackMem_568 (coe v4)) (coe d_heapMem_570 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v4)) (coe d_left_576 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.live-frames
d_live'45'frames_1784 ::
  T_AllocState_642 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_1784 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_748 (coe v0))
         (coe d_frame'45'slots_752 (coe v0)))
      (coe d_saved'45'frames_750 (coe v0))
-- Once.CCC.Machine.SMCore.ExecFinal.in-window
d_in'45'window_1788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_1788 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    du_win'45'pick_1606
                    (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__98 v0 v6 v2)
                    (coe ltInt (coe v3) (coe v7))
                    (coe d_in'45'window_1788 (coe v0) (coe v5) (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate
d_stack'45'gate_1804 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_1804 ~v0 v1 v2 = du_stack'45'gate_1804 v1 v2
du_stack'45'gate_1804 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_1804 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.CCC.Machine.SMCore.ExecFinal.live-size
d_live'45'size_1808 :: T_AllocState_642 -> Integer -> Integer
d_live'45'size_1808 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_760 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_758 v0 v1)
-- Once.CCC.Machine.SMCore.ExecFinal.rec-at
d_rec'45'at_1814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_1814 ~v0 v1 v2 = du_rec'45'at_1814 v1 v2
du_rec'45'at_1814 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_1814 v0 v1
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
d_rec'45'gate_1818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_1818 ~v0 v1 v2 = du_rec'45'gate_1818 v1 v2
du_rec'45'gate_1818 ::
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_1818 v0 v1
  = coe
      du_rec'45'at_1814 (coe d_next'45'heap'45'ref_756 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.ExecFinal.frame-gate
d_frame'45'gate_1824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_1824 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe
                    du_stack'45'gate_1804
                    (coe
                       d_in'45'window_1788 (coe v0)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe d_current'45'frame_748 (coe v1))
                             (coe d_frame'45'slots_752 (coe v1)))
                          (coe d_saved'45'frames_750 (coe v1)))
                       (coe v5) (coe addInt (coe v2) (coe v6)))
                    (coe v4)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5 -> coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.heap-gate
d_heap'45'gate_1844 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_1844 ~v0 v1 = du_heap'45'gate_1844 v1
du_heap'45'gate_1844 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_1844 v0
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
d_stack'45'gate'45'or_1852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_1852 ~v0 v1 ~v2
  = du_stack'45'gate'45'or_1852 v1
du_stack'45'gate'45'or_1852 ::
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_1852 v0
  = if coe v0
      then coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate-true
d_stack'45'gate'45'true_1862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_1862 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.gate-or
d_gate'45'or_1874 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_1874 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
        -> coe
             du_stack'45'gate'45'or_1852
             (coe
                d_in'45'window_1788 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe d_current'45'frame_748 (coe v1))
                      (coe d_frame'45'slots_752 (coe v1)))
                   (coe d_saved'45'frames_750 (coe v1)))
                (coe v4) (coe addInt (coe v2) (coe v5)))
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.range-ok
d_range'45'ok_1890 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_1890 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                C_SV'45'Ptr_68 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
                         -> coe
                              d_in'45'window_1788 (coe v0) (coe v1) (coe v6)
                              (coe addInt (coe v4) (coe v7))
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> MAlonzo.RTE.mazUnreachableError
                C_SV'45'Tag_70 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                C_SV'45'Lit_74 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                C_SV'45'Code_76 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecFinal.ans-ok
d_ans'45'ok_1918 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_1918 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                C_SV'45'Ptr_68 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
                         -> coe
                              d_in'45'window_1788 (coe v0) (coe v1) (coe v6)
                              (coe addInt (coe v4) (coe v7))
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> MAlonzo.RTE.mazUnreachableError
                C_SV'45'Tag_70 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                C_SV'45'Lit_74 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                C_SV'45'Code_76 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecFinal.exec
d_exec_1946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_1594 -> T_LocState_548 -> T_LocState_548
d_exec_1946 v0 v1
  = case coe v1 of
      C_load_1598 v2 v3
        -> coe
             (\ v4 ->
                coe
                  du_exec'45'load'45'via'45'resolved_1678 v2
                  (coe du_resolveSourceExt_1564 (coe d_regs_566 (coe v4)) (coe v3))
                  v4)
      C_store_1600 v2 v3
        -> coe
             (\ v4 ->
                coe
                  d_exec'45'store'45'via'45'resolved_1690 v0
                  (coe du_resolveSourceExt_1564 (coe d_regs_566 (coe v4)) (coe v2))
                  (coe du_readReg_164 (coe d_regs_566 (coe v4)) (coe v3)) v4)
      C_mov_1602 v2 v3
        -> coe
             (\ v4 ->
                coe
                  C_mkLocState_580
                  (coe
                     du_writeReg_176 (d_regs_566 (coe v4)) v2
                     (coe du_readReg_164 (coe d_regs_566 (coe v4)) (coe v3)))
                  (coe d_stackMem_568 (coe v4)) (coe d_heapMem_570 (coe v4))
                  (coe d_halted_572 (coe v4)) (coe d_ev'45'log_574 (coe v4))
                  (coe d_left_576 (coe v4)) (coe d_faulted_578 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-just
d_exec'45'load'45'just_1972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_1972 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-nothing
d_exec'45'load'45'nothing_1978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_1978 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.execList
d_execList_1980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_1594] -> T_LocState_548 -> T_LocState_548
d_execList_1980 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> let v5 = d_halted_572 (coe v2) in
           coe
             (if coe v5
                then coe v2
                else coe
                       d_execList_1980 (coe v0) (coe v4) (coe d_exec_1946 v0 v3 v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame
d_clear'45'frame_2012 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_2012 v0 = coe d_clear'45'frame_882 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame-aux
d_clear'45'frame'45'aux_2014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_2014 ~v0 = du_clear'45'frame'45'aux_2014
du_clear'45'frame'45'aux_2014 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_2014 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_876 v4 v5 v6
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame-just
d_clear'45'frame'45'just_2016 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_2016 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.clearBlock
d_clearBlock_2018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_2018 ~v0 = du_clearBlock_2018
du_clearBlock_2018 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_2018 = coe du_clearBlock_982
-- Once.CCC.Machine.SMCore.ExecLemmas._.clearBlock-aux
d_clearBlock'45'aux_2020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_2020 ~v0 = du_clearBlock'45'aux_2020
du_clearBlock'45'aux_2020 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_2020 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_978 v2 v3
-- Once.CCC.Machine.SMCore.ExecLemmas._.readHeapLoc
d_readHeapLoc_2022 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_2022 v0 v1 = coe d_heapMem_570 v0 v1
-- Once.CCC.Machine.SMCore.ExecLemmas._.readLoc
d_readLoc_2024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_2024 ~v0 = du_readLoc_2024
du_readLoc_2024 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_2024 = coe du_readLoc_826
-- Once.CCC.Machine.SMCore.ExecLemmas._.readStackLoc
d_readStackLoc_2026 ::
  T_LocState_548 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_2026 v0 v1 v2 = coe d_stackMem_568 v0 v1 v2
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeHeapMem
d_writeHeapMem_2028 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_2028 ~v0 = du_writeHeapMem_2028
du_writeHeapMem_2028 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_2028 = coe du_writeHeapMem_964
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeHeapMem-aux
d_writeHeapMem'45'aux_2030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_2030 ~v0 = du_writeHeapMem'45'aux_2030
du_writeHeapMem'45'aux_2030 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_2030 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_958 v2 v3 v4
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc
d_writeLoc_2032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548
d_writeLoc_2032 v0 = coe d_writeLoc_1008 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-halted
d_writeLoc'45'halted_2034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_2034 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_2036 ::
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_2036 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2038 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_548 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2040 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2042 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2042 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-regs
d_writeLoc'45'regs_2044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_2044 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_2046 ::
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_2046 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLocToHeap
d_writeLocToHeap_2048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_548
d_writeLocToHeap_2048 ~v0 = du_writeLocToHeap_2048
du_writeLocToHeap_2048 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_548
du_writeLocToHeap_2048 = coe du_writeLocToHeap_1000
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLocToStack
d_writeLocToStack_2050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_548
d_writeLocToStack_2050 v0 = coe d_writeLocToStack_990 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeStackMem
d_writeStackMem_2052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_2052 v0 = coe d_writeStackMem_854 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeStackMem-aux
d_writeStackMem'45'aux_2054 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_2054 ~v0 = du_writeStackMem'45'aux_2054
du_writeStackMem'45'aux_2054 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_2054 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_846 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.ExecLemmas._.ans-ok
d_ans'45'ok_2058 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_2058 v0 = coe d_ans'45'ok_1918 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec
d_exec_2060 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_1594 -> T_LocState_548 -> T_LocState_548
d_exec_2060 v0 = coe d_exec_1946 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_2062 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'addr'45'at'45'resolved_2062 ~v0
  = du_exec'45'addr'45'at'45'resolved_2062
du_exec'45'addr'45'at'45'resolved_2062 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'addr'45'at'45'resolved_2062
  = coe du_exec'45'addr'45'at'45'resolved_1764
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_2064 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'addr'45'in'45'block_2064 ~v0
  = du_exec'45'addr'45'in'45'block_2064
du_exec'45'addr'45'in'45'block_2064 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'addr'45'in'45'block_2064
  = coe du_exec'45'addr'45'in'45'block_1752
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_2066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'load'45'at'45'resolved_2066 ~v0
  = du_exec'45'load'45'at'45'resolved_2066
du_exec'45'load'45'at'45'resolved_2066 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'load'45'at'45'resolved_2066
  = coe du_exec'45'load'45'at'45'resolved_1700
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-just
d_exec'45'load'45'just_2068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_2068 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-nothing
d_exec'45'load'45'nothing_2070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_2070 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_2072 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'load'45'via'45'resolved_2072 ~v0
  = du_exec'45'load'45'via'45'resolved_2072
du_exec'45'load'45'via'45'resolved_2072 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'load'45'via'45'resolved_2072
  = coe du_exec'45'load'45'via'45'resolved_1678
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-with-value
d_exec'45'load'45'with'45'value_2074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'load'45'with'45'value_2074 ~v0
  = du_exec'45'load'45'with'45'value_2074
du_exec'45'load'45'with'45'value_2074 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
du_exec'45'load'45'with'45'value_2074
  = coe du_exec'45'load'45'with'45'value_1666
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_2076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'at'45'resolved_2076 v0
  = coe d_exec'45'store'45'at'45'resolved_1734 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-in-block
d_exec'45'store'45'in'45'block_2078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'in'45'block_2078 v0
  = coe d_exec'45'store'45'in'45'block_1724 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_2080 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'via'45'resolved_2080 v0
  = coe d_exec'45'store'45'via'45'resolved_1690 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.execList
d_execList_2082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_1594] -> T_LocState_548 -> T_LocState_548
d_execList_2082 v0 = coe d_execList_1980 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.frame-gate
d_frame'45'gate_2084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_2084 v0 = coe d_frame'45'gate_1824 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.gate-or
d_gate'45'or_2086 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_2086 v0 = coe d_gate'45'or_1874 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.heap-gate
d_heap'45'gate_2088 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_2088 ~v0 = du_heap'45'gate_2088
du_heap'45'gate_2088 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_2088 = coe du_heap'45'gate_1844
-- Once.CCC.Machine.SMCore.ExecLemmas._.in-block?
d_in'45'block'63'_2090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_2090 ~v0 = du_in'45'block'63'_2090
du_in'45'block'63'_2090 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_2090 = coe du_in'45'block'63'_1716
-- Once.CCC.Machine.SMCore.ExecLemmas._.in-window
d_in'45'window_2092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_2092 v0 = coe d_in'45'window_1788 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.live-frames
d_live'45'frames_2094 ::
  T_AllocState_642 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_2094 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_748 (coe v0))
         (coe d_frame'45'slots_752 (coe v0)))
      (coe d_saved'45'frames_750 (coe v0))
-- Once.CCC.Machine.SMCore.ExecLemmas._.live-size
d_live'45'size_2096 :: T_AllocState_642 -> Integer -> Integer
d_live'45'size_2096 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_760 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_758 v0 v1)
-- Once.CCC.Machine.SMCore.ExecLemmas._.range-ok
d_range'45'ok_2098 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_2098 v0 = coe d_range'45'ok_1890 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-at
d_rec'45'at_2100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_2100 ~v0 = du_rec'45'at_2100
du_rec'45'at_2100 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_2100 = coe du_rec'45'at_1814
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-gate
d_rec'45'gate_2102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_2102 ~v0 = du_rec'45'gate_2102
du_rec'45'gate_2102 ::
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_2102 = coe du_rec'45'gate_1818
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate
d_stack'45'gate_2104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_2104 ~v0 = du_stack'45'gate_2104
du_stack'45'gate_2104 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_2104 = coe du_stack'45'gate_1804
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate-or
d_stack'45'gate'45'or_2106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_2106 ~v0 = du_stack'45'gate'45'or_2106
du_stack'45'gate'45'or_2106 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_2106 v0 v1
  = coe du_stack'45'gate'45'or_1852 v0
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate-true
d_stack'45'gate'45'true_2108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_2108 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.resolved-readLoc
d_resolved'45'readLoc_2110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 -> T_LocSourceExt_1546 -> Maybe T_StoredValue_64
d_resolved'45'readLoc_2110 ~v0 v1 v2
  = du_resolved'45'readLoc_2110 v1 v2
du_resolved'45'readLoc_2110 ::
  T_LocState_548 -> T_LocSourceExt_1546 -> Maybe T_StoredValue_64
du_resolved'45'readLoc_2110 v0 v1
  = let v2
          = coe
              du_resolveSourceExt_1564 (coe d_regs_566 (coe v0)) (coe v1) in
    coe
      (case coe v2 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> coe du_readLoc_826 (coe v0) (coe v3)
         MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecLemmas.load-result
d_load'45'result_2140 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_1546 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'result_2140 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-reg
d_load'45'preserves'45'reg_2210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_1546 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'reg_2210 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-failed-resolve-preserves
d_load'45'failed'45'resolve'45'preserves_2286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_1546 ->
  T_LocState_548 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'failed'45'resolve'45'preserves_2286 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-failed-read-preserves
d_load'45'failed'45'read'45'preserves_2316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_1546 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'failed'45'read'45'preserves_2316 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-stackMem
d_load'45'preserves'45'stackMem_2372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_1546 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'stackMem_2372 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-heapMem
d_load'45'preserves'45'heapMem_2424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_1546 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'heapMem_2424 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-result
d_mov'45'result_2476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'result_2476 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-reg
d_mov'45'preserves'45'reg_2492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_548 ->
  T_AbstractReg_54 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'reg_2492 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-stackMem
d_mov'45'preserves'45'stackMem_2510 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'stackMem_2510 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-heapMem
d_mov'45'preserves'45'heapMem_2524 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'heapMem_2524 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-halted
d_load'45'preserves'45'halted_2542 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_1546 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'halted_2542 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-no-halt
d_load'45'no'45'halt_2608 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_1546 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'no'45'halt_2608 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.readLoc-stackMem-eq
d_readLoc'45'stackMem'45'eq_2632 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_readLoc'45'stackMem'45'eq_2632 = erased
-- Once.CCC.Machine.SMCore.FlatCtrl
d_FlatCtrl_2660 = ()
data T_FlatCtrl_2660
  = C_c'45'label_2662 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'jmp_2664 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'branch'45'tag'45'zero_2666 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'entry_2668 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
                      Integer |
    C_c'45'ret_2670 Integer |
    C_c'45'call'45'fn_2672 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 |
    C_c'45'start_2674 Integer Integer | C_c'45'leave_2676
-- Once.CCC.Machine.SMCore.rec-size
d_rec'45'size_2684 :: Integer
d_rec'45'size_2684 = coe (64 :: Integer)
-- Once.CCC.Machine.SMCore.RecW
d_RecW_2686 :: Integer -> ()
d_RecW_2686 = erased
-- Once.CCC.Machine.SMCore.recw-<
d_recw'45''60'_2692 ::
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_recw'45''60'_2692 ~v0 v1 = du_recw'45''60'_2692 v1
du_recw'45''60'_2692 ::
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_recw'45''60'_2692 v0 = coe v0
-- Once.CCC.Machine.SMCore.start-stack-words
d_start'45'stack'45'words_2698 :: Integer
d_start'45'stack'45'words_2698 = coe (32768 :: Integer)
-- Once.CCC.Machine.SMCore.Room
d_Room_2700 = ()
data T_Room_2700 = C_room_2710 Integer Integer
-- Once.CCC.Machine.SMCore.Room.room-h
d_room'45'h_2706 :: T_Room_2700 -> Integer
d_room'45'h_2706 v0
  = case coe v0 of
      C_room_2710 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Room.room-s
d_room'45's_2708 :: T_Room_2700 -> Integer
d_room'45's_2708 v0
  = case coe v0 of
      C_room_2710 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Place
d_Place_2712 = ()
data T_Place_2712
  = C_p'45'slot_2714 Integer |
    C_p'45'at_2716 T_AbstractReg_54 Integer | C_p'45'rec_2718 Integer
-- Once.CCC.Machine.SMCore.Src
d_Src_2720 = ()
data T_Src_2720
  = C_s'45'reg_2722 T_AbstractReg_54 |
    C_s'45'word_2724 T_Place_2712 | C_s'45'addr'45'slot_2726 Integer |
    C_s'45'addr'45'at_2728 T_AbstractReg_54 Integer |
    C_s'45'tag_2730 Integer |
    C_s'45'const_2736 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                      MAlonzo.Code.Once.Type.T_FitsInReg_24 AgdaAny |
    C_s'45'code_2738 MAlonzo.Code.Once.CCC.Label.T_LabelId_6
-- Once.CCC.Machine.SMCore.AbstractInstr
d_AbstractInstr_2740 = ()
data T_AbstractInstr_2740
  = C_instr'45'load_2742 T_Src_2720 T_AbstractReg_54 |
    C_instr'45'store_2744 T_AbstractReg_54 T_Place_2712 |
    C_instr'45'call'45'closure_2746 |
    C_instr'45'sigop_2752 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                          MAlonzo.Code.Once.Spec.Type.T_Ty_8
                          MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 |
    C_instr'45'save'45'closure'45'reg_2754 |
    C_instr'45'alloc'45'heap_2756 Integer | C_instr'45'reg'45'op_2758 |
    C_instr'45'ctrl_2760 T_FlatCtrl_2660 |
    C_instr'45'free'45'heap_2762 Integer |
    C_instr'45'room_2764 T_Room_2700
-- Once.CCC.Machine.SMCore.CallI
d_CallI_2820 :: T_AbstractInstr_2740 -> ()
d_CallI_2820 = erased
-- Once.CCC.Machine.SMCore.AbstractTrace
d_AbstractTrace_2822 :: ()
d_AbstractTrace_2822 = erased
-- Once.CCC.Machine.SMCore.CompUnit
d_CompUnit_2824 = ()
data T_CompUnit_2824
  = C_unit_2838 Integer [T_AbstractInstr_2740]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.CCC.Machine.SMCore.CompUnit.entry-budget
d_entry'45'budget_2832 :: T_CompUnit_2824 -> Integer
d_entry'45'budget_2832 v0
  = case coe v0 of
      C_unit_2838 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.CompUnit.entry
d_entry_2834 :: T_CompUnit_2824 -> [T_AbstractInstr_2740]
d_entry_2834 v0
  = case coe v0 of
      C_unit_2838 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.CompUnit.blocks
d_blocks_2836 ::
  T_CompUnit_2824 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_blocks_2836 v0
  = case coe v0 of
      C_unit_2838 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.block-layout
d_block'45'layout_2840 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [T_AbstractInstr_2740]
d_block'45'layout_2840 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       C_instr'45'ctrl_2760
                       (coe
                          C_c'45'entry_2668
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v1))
                          (coe v3)))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe C_instr'45'ctrl_2760 (coe C_c'45'ret_2670 (coe v3)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.blocks-layout
d_blocks'45'layout_2848 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [T_AbstractInstr_2740]
d_blocks'45'layout_2848 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_block'45'layout_2840 (coe v1))
             (coe d_blocks'45'layout_2848 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.blocks-layout-++
d_blocks'45'layout'45''43''43'_2858 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_blocks'45'layout'45''43''43'_2858 = erased
-- Once.CCC.Machine.SMCore.link
d_link_2870 :: T_CompUnit_2824 -> [T_AbstractInstr_2740]
d_link_2870 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_2834 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            C_instr'45'ctrl_2760
            (coe C_c'45'ret_2670 (coe d_entry'45'budget_2832 (coe v0))))
         (coe d_blocks'45'layout_2848 (coe d_blocks_2836 (coe v0))))
-- Once.CCC.Machine.SMCore.link-top
d_link'45'top_2874 :: T_CompUnit_2824 -> [T_AbstractInstr_2740]
d_link'45'top_2874 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_2834 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe C_instr'45'ctrl_2760 (coe C_c'45'leave_2676))
         (coe d_blocks'45'layout_2848 (coe d_blocks_2836 (coe v0))))
-- Once.CCC.Machine.SMCore.link-pre
d_link'45'pre_2878 ::
  T_CompUnit_2824 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> [T_AbstractInstr_2740]
d_link'45'pre_2878 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_2834 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            C_instr'45'ctrl_2760
            (coe C_c'45'ret_2670 (coe d_entry'45'budget_2832 (coe v0))))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe d_blocks'45'layout_2848 (coe v1))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  C_instr'45'ctrl_2760
                  (coe
                     C_c'45'entry_2668
                     (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
                     (coe v3)))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Machine.SMCore.link-post
d_link'45'post_2888 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [T_AbstractInstr_2740]
d_link'45'post_2888 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe C_instr'45'ctrl_2760 (coe C_c'45'ret_2670 (coe v1)))
      (coe d_blocks'45'layout_2848 (coe v0))
-- Once.CCC.Machine.SMCore.link-block-split
d_link'45'block'45'split_2906 ::
  T_CompUnit_2824 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_AbstractInstr_2740] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_link'45'block'45'split_2906 = erased
-- Once.CCC.Machine.SMCore._.inner
d_inner_2926 ::
  T_CompUnit_2824 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_AbstractInstr_2740] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inner_2926 = erased
-- Once.CCC.Machine.SMCore.in-memory?
d_in'45'memory'63'_2934 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Bool
d_in'45'memory'63'_2934 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.in-memory-nofit
d_in'45'memory'45'nofit_2946 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_in'45'memory'45'nofit_2946 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame
d_clear'45'frame_3006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_3006 v0 = coe d_clear'45'frame_882 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame-aux
d_clear'45'frame'45'aux_3008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_3008 ~v0 = du_clear'45'frame'45'aux_3008
du_clear'45'frame'45'aux_3008 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_3008 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_876 v4 v5 v6
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame-just
d_clear'45'frame'45'just_3010 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_3010 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.clearBlock
d_clearBlock_3012 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_3012 ~v0 = du_clearBlock_3012
du_clearBlock_3012 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_3012 = coe du_clearBlock_982
-- Once.CCC.Machine.SMCore.AbstractExec._.clearBlock-aux
d_clearBlock'45'aux_3014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_3014 ~v0 = du_clearBlock'45'aux_3014
du_clearBlock'45'aux_3014 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_3014 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_978 v2 v3
-- Once.CCC.Machine.SMCore.AbstractExec._.readHeapLoc
d_readHeapLoc_3016 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_3016 v0 v1 = coe d_heapMem_570 v0 v1
-- Once.CCC.Machine.SMCore.AbstractExec._.readLoc
d_readLoc_3018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_3018 ~v0 = du_readLoc_3018
du_readLoc_3018 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_3018 = coe du_readLoc_826
-- Once.CCC.Machine.SMCore.AbstractExec._.readStackLoc
d_readStackLoc_3020 ::
  T_LocState_548 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_3020 v0 v1 v2 = coe d_stackMem_568 v0 v1 v2
-- Once.CCC.Machine.SMCore.AbstractExec._.writeHeapMem
d_writeHeapMem_3022 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_3022 ~v0 = du_writeHeapMem_3022
du_writeHeapMem_3022 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_3022 = coe du_writeHeapMem_964
-- Once.CCC.Machine.SMCore.AbstractExec._.writeHeapMem-aux
d_writeHeapMem'45'aux_3024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_3024 ~v0 = du_writeHeapMem'45'aux_3024
du_writeHeapMem'45'aux_3024 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_3024 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_958 v2 v3 v4
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc
d_writeLoc_3026 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548
d_writeLoc_3026 v0 = coe d_writeLoc_1008 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-halted
d_writeLoc'45'halted_3028 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_3028 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_3030 ::
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_3030 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_3032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_3032 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_3034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_548 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_3034 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_3036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_3036 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-regs
d_writeLoc'45'regs_3038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_3038 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_3040 ::
  T_LocState_548 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_3040 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLocToHeap
d_writeLocToHeap_3042 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_548
d_writeLocToHeap_3042 ~v0 = du_writeLocToHeap_3042
du_writeLocToHeap_3042 ::
  T_LocState_548 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_548
du_writeLocToHeap_3042 = coe du_writeLocToHeap_1000
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLocToStack
d_writeLocToStack_3044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_548
d_writeLocToStack_3044 v0 = coe d_writeLocToStack_990 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeStackMem
d_writeStackMem_3046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_3046 v0 = coe d_writeStackMem_854 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeStackMem-aux
d_writeStackMem'45'aux_3048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_3048 ~v0 = du_writeStackMem'45'aux_3048
du_writeStackMem'45'aux_3048 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_3048 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_846 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.AbstractExec._.ans-ok
d_ans'45'ok_3052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_3052 v0 = coe d_ans'45'ok_1918 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec
d_exec_3054 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_1594 -> T_LocState_548 -> T_LocState_548
d_exec_3054 v0 = coe d_exec_1946 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_3056 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'addr'45'at'45'resolved_3056 ~v0
  = du_exec'45'addr'45'at'45'resolved_3056
du_exec'45'addr'45'at'45'resolved_3056 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'addr'45'at'45'resolved_3056
  = coe du_exec'45'addr'45'at'45'resolved_1764
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_3058 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'addr'45'in'45'block_3058 ~v0
  = du_exec'45'addr'45'in'45'block_3058
du_exec'45'addr'45'in'45'block_3058 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'addr'45'in'45'block_3058
  = coe du_exec'45'addr'45'in'45'block_1752
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_3060 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'load'45'at'45'resolved_3060 ~v0
  = du_exec'45'load'45'at'45'resolved_3060
du_exec'45'load'45'at'45'resolved_3060 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'load'45'at'45'resolved_3060
  = coe du_exec'45'load'45'at'45'resolved_1700
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-just
d_exec'45'load'45'just_3062 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_3062 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-nothing
d_exec'45'load'45'nothing_3064 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_548 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_3064 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_3066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_exec'45'load'45'via'45'resolved_3066 ~v0
  = du_exec'45'load'45'via'45'resolved_3066
du_exec'45'load'45'via'45'resolved_3066 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
du_exec'45'load'45'via'45'resolved_3066
  = coe du_exec'45'load'45'via'45'resolved_1678
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-with-value
d_exec'45'load'45'with'45'value_3068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'load'45'with'45'value_3068 ~v0
  = du_exec'45'load'45'with'45'value_3068
du_exec'45'load'45'with'45'value_3068 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
du_exec'45'load'45'with'45'value_3068
  = coe du_exec'45'load'45'with'45'value_1666
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_3070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'at'45'resolved_3070 v0
  = coe d_exec'45'store'45'at'45'resolved_1734 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-in-block
d_exec'45'store'45'in'45'block_3072 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'in'45'block_3072 v0
  = coe d_exec'45'store'45'in'45'block_1724 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_3074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_548 -> T_LocState_548
d_exec'45'store'45'via'45'resolved_3074 v0
  = coe d_exec'45'store'45'via'45'resolved_1690 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.execList
d_execList_3076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_1594] -> T_LocState_548 -> T_LocState_548
d_execList_3076 v0 = coe d_execList_1980 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.frame-gate
d_frame'45'gate_3078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_3078 v0 = coe d_frame'45'gate_1824 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.gate-or
d_gate'45'or_3080 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_3080 v0 = coe d_gate'45'or_1874 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.heap-gate
d_heap'45'gate_3082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_3082 ~v0 = du_heap'45'gate_3082
du_heap'45'gate_3082 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_3082 = coe du_heap'45'gate_1844
-- Once.CCC.Machine.SMCore.AbstractExec._.in-block?
d_in'45'block'63'_3084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_3084 ~v0 = du_in'45'block'63'_3084
du_in'45'block'63'_3084 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_3084 = coe du_in'45'block'63'_1716
-- Once.CCC.Machine.SMCore.AbstractExec._.in-window
d_in'45'window_3086 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_3086 v0 = coe d_in'45'window_1788 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.live-frames
d_live'45'frames_3088 ::
  T_AllocState_642 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_3088 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_748 (coe v0))
         (coe d_frame'45'slots_752 (coe v0)))
      (coe d_saved'45'frames_750 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.live-size
d_live'45'size_3090 :: T_AllocState_642 -> Integer -> Integer
d_live'45'size_3090 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_760 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_758 v0 v1)
-- Once.CCC.Machine.SMCore.AbstractExec._.range-ok
d_range'45'ok_3092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_3092 v0 = coe d_range'45'ok_1890 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-at
d_rec'45'at_3094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_3094 ~v0 = du_rec'45'at_3094
du_rec'45'at_3094 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_3094 = coe du_rec'45'at_1814
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-gate
d_rec'45'gate_3096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_3096 ~v0 = du_rec'45'gate_3096
du_rec'45'gate_3096 ::
  T_AllocState_642 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_3096 = coe du_rec'45'gate_1818
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate
d_stack'45'gate_3098 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_3098 ~v0 = du_stack'45'gate_3098
du_stack'45'gate_3098 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_3098 = coe du_stack'45'gate_1804
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate-or
d_stack'45'gate'45'or_3100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_3100 ~v0 = du_stack'45'gate'45'or_3100
du_stack'45'gate'45'or_3100 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_3100 v0 v1
  = coe du_stack'45'gate'45'or_1852 v0
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate-true
d_stack'45'gate'45'true_3102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_3102 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-with-value
d_exec'45'load'45'from'45'slot'45'with'45'value_3104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  T_LocState_548 ->
  T_AllocState_642 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'load'45'from'45'slot'45'with'45'value_3104 ~v0 v1 v2 v3
  = du_exec'45'load'45'from'45'slot'45'with'45'value_3104 v1 v2 v3
du_exec'45'load'45'from'45'slot'45'with'45'value_3104 ::
  Maybe T_StoredValue_64 ->
  T_LocState_548 ->
  T_AllocState_642 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'load'45'from'45'slot'45'with'45'value_3104 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_exec'45'load'45'with'45'value_1666 (coe C_Output_58) v0 v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-with-value
d_exec'45'restore'45'input'45'with'45'value_3112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  T_LocState_548 ->
  T_AllocState_642 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'restore'45'input'45'with'45'value_3112 ~v0 v1 v2 v3
  = du_exec'45'restore'45'input'45'with'45'value_3112 v1 v2 v3
du_exec'45'restore'45'input'45'with'45'value_3112 ::
  Maybe T_StoredValue_64 ->
  T_LocState_548 ->
  T_AllocState_642 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'restore'45'input'45'with'45'value_3112 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_exec'45'load'45'with'45'value_1666 (coe C_Input1_56) v0 v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-just
d_exec'45'load'45'from'45'slot'45'just_3126 ::
  T_StoredValue_64 ->
  T_LocState_548 ->
  T_AllocState_642 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'from'45'slot'45'just_3126 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-nothing
d_exec'45'load'45'from'45'slot'45'nothing_3132 ::
  T_LocState_548 ->
  T_AllocState_642 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'from'45'slot'45'nothing_3132 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-just
d_exec'45'restore'45'input'45'just_3140 ::
  T_StoredValue_64 ->
  T_LocState_548 ->
  T_AllocState_642 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'restore'45'input'45'just_3140 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-nothing
d_exec'45'restore'45'input'45'nothing_3146 ::
  T_LocState_548 ->
  T_AllocState_642 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'restore'45'input'45'nothing_3146 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.unit-storedvalue
d_unit'45'storedvalue_3148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64
d_unit'45'storedvalue_3148 ~v0 = du_unit'45'storedvalue_3148
du_unit'45'storedvalue_3148 :: T_StoredValue_64
du_unit'45'storedvalue_3148
  = coe
      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.combine-typed
d_combine'45'typed_3154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe AgdaAny ->
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_combine'45'typed_3154 ~v0 ~v1 ~v2 v3 v4
  = du_combine'45'typed_3154 v3 v4
du_combine'45'typed_3154 ::
  Maybe AgdaAny ->
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_combine'45'typed_3154 v0 v1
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
d_readTyped'45'int_3160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 -> Maybe Integer
d_readTyped'45'int_3160 ~v0 v1 = du_readTyped'45'int_3160 v1
du_readTyped'45'int_3160 :: Maybe T_StoredValue_64 -> Maybe Integer
du_readTyped'45'int_3160 v0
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
d_readTyped'45'float_3164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 -> Maybe Integer
d_readTyped'45'float_3164 ~v0 v1 = du_readTyped'45'float_3164 v1
du_readTyped'45'float_3164 ::
  Maybe T_StoredValue_64 -> Maybe Integer
du_readTyped'45'float_3164 v0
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
d_readTyped'45'cell_3170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 -> Maybe AgdaAny
d_readTyped'45'cell_3170 ~v0 ~v1 v2 v3 v4
  = du_readTyped'45'cell_3170 v2 v3 v4
du_readTyped'45'cell_3170 ::
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 -> Maybe AgdaAny
du_readTyped'45'cell_3170 v0 v1 v2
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
d_readTyped'45'pair_3206 ::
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
d_readTyped'45'pair_3206 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_readTyped'45'pair_3206 v3 v4 v5 v6 v7 v8
du_readTyped'45'pair_3206 ::
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_readTyped'45'pair_3206 v0 v1 v2 v3 v4 v5
  = coe
      du_combine'45'typed_3154
      (coe du_readTyped'45'cell_3170 (coe v0) (coe v2) (coe v4))
      (coe du_readTyped'45'cell_3170 (coe v1) (coe v3) (coe v5))
-- Once.CCC.Machine.SMCore.AbstractExec.readReg-typed
d_readReg'45'typed_3222 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_StoredValue_64 -> Maybe AgdaAny
d_readReg'45'typed_3222 ~v0 v1 v2 = du_readReg'45'typed_3222 v1 v2
du_readReg'45'typed_3222 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_StoredValue_64 -> Maybe AgdaAny
du_readReg'45'typed_3222 v0 v1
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
d_readTyped'45'sum_3232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_readTyped'45'sum_3232 ~v0 ~v1 ~v2 v3 v4 v5 v6
  = du_readTyped'45'sum_3232 v3 v4 v5 v6
du_readTyped'45'sum_3232 ::
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_readTyped'45'sum_3232 v0 v1 v2 v3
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
d_tsize_3276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
d_tsize_3276 ~v0 v1 = du_tsize_3276 v1
du_tsize_3276 :: MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
du_tsize_3276 v0
  = let v1 = 1 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe (0 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe (0 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe
                addInt (coe du_tsize_3276 (coe v2)) (coe du_tsize_3276 (coe v3))
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe du_tsize_3276 (coe v2)) (coe du_tsize_3276 (coe v3)))
         MAlonzo.Code.Once.Spec.Type.C_Int_32 -> coe (1 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C_Float_34 -> coe (1 :: Integer)
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped
d_readTyped_3288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> Maybe AgdaAny
d_readTyped_3288 ~v0 v1 v2 v3 = du_readTyped_3288 v1 v2 v3
du_readTyped_3288 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> Maybe AgdaAny
du_readTyped_3288 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v4 v5
           -> coe
                du_combine'45'typed_3154
                (coe du_readTyped_3288 (coe v4) (coe v1) (coe v2))
                (coe
                   du_readTyped_3288 (coe v5)
                   (coe du_offsetLoc_90 (coe v1) (coe du_tsize_3276 (coe v4)))
                   (coe v2))
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v4 v5
           -> coe
                du_readTyped'45'sum_3232
                (coe
                   (\ v6 ->
                      coe
                        du_readTyped_3288 (coe v4) (coe du_sucLoc_80 (coe v1)) (coe v2)))
                (coe
                   (\ v6 ->
                      coe
                        du_readTyped_3288 (coe v5) (coe du_sucLoc_80 (coe v1)) (coe v2)))
                (coe du_readLoc_826 (coe v2) (coe v1))
                (coe du_readLoc_826 (coe v2) (coe du_sucLoc_80 (coe v1)))
         MAlonzo.Code.Once.Spec.Type.C_Int_32
           -> coe
                du_readTyped'45'int_3160 (coe du_readLoc_826 (coe v2) (coe v1))
         MAlonzo.Code.Once.Spec.Type.C_Float_34
           -> coe
                du_readTyped'45'float_3164 (coe du_readLoc_826 (coe v2) (coe v1))
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.AbstractExec.zero-word
d_zero'45'word_3326 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64
d_zero'45'word_3326 ~v0 = du_zero'45'word_3326
du_zero'45'word_3326 :: T_StoredValue_64
du_zero'45'word_3326
  = coe
      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.writeZeros
d_writeZeros_3328 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_writeZeros_3328 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_writeZeros_3328 (coe v0) (coe v4) (coe du_sucLoc_80 (coe v2))
                (coe
                   d_writeLoc_1008 (coe v0) (coe v3) (coe v2)
                   (coe du_zero'45'word_3326)))
-- Once.CCC.Machine.SMCore.AbstractExec.writeTyped
d_writeTyped_3342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> T_LocState_548
d_writeTyped_3342 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v4
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    d_writeTyped_3342 (coe v0) (coe v6) (coe v8)
                    (coe du_offsetLoc_90 (coe v3) (coe du_tsize_3276 (coe v5)))
                    (coe
                       d_writeTyped_3342 (coe v0) (coe v5) (coe v7) (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v5 v6
        -> case coe v2 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
               -> coe
                    d_writeZeros_3328 (coe v0)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_3276 (coe v5)) (coe du_tsize_3276 (coe v6)))
                       (coe du_tsize_3276 (coe v5)))
                    (coe
                       du_offsetLoc_90 (coe v3)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_3276 (coe v5))))
                    (coe
                       d_writeTyped_3342 (coe v0) (coe v5) (coe v7)
                       (coe du_sucLoc_80 (coe v3))
                       (coe
                          d_writeLoc_1008 (coe v0) (coe v4) (coe v3)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer)))))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
               -> coe
                    d_writeZeros_3328 (coe v0)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_3276 (coe v5)) (coe du_tsize_3276 (coe v6)))
                       (coe du_tsize_3276 (coe v6)))
                    (coe
                       du_offsetLoc_90 (coe v3)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_3276 (coe v6))))
                    (coe
                       d_writeTyped_3342 (coe v0) (coe v6) (coe v7)
                       (coe du_sucLoc_80 (coe v3))
                       (coe
                          d_writeLoc_1008 (coe v0) (coe v4) (coe v3)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe
             d_writeLoc_1008 (coe v0) (coe v4) (coe v3)
             (coe
                C_SV'45'Lit_74 (coe v1)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v2))
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             d_writeLoc_1008 (coe v0) (coe v4) (coe v3)
             (coe
                C_SV'45'Lit_74 (coe v1)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v2))
      _ -> coe v4
-- Once.CCC.Machine.SMCore.AbstractExec.PlainWord
d_PlainWord_3396 a0 a1 = ()
data T_PlainWord_3396 = C_pw'45'lit_3404 | C_pw'45'tag_3408
-- Once.CCC.Machine.SMCore.AbstractExec.zeros-keeps
d_zeros'45'keeps_3424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 -> ()) ->
  (T_LocState_548 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_3396 -> AgdaAny -> AgdaAny) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> AgdaAny -> AgdaAny
d_zeros'45'keeps_3424 v0 ~v1 v2 v3 v4 v5 v6
  = du_zeros'45'keeps_3424 v0 v2 v3 v4 v5 v6
du_zeros'45'keeps_3424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_3396 -> AgdaAny -> AgdaAny) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> AgdaAny -> AgdaAny
du_zeros'45'keeps_3424 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      0 -> coe v5
      _ -> let v6 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_zeros'45'keeps_3424 (coe v0) (coe v1) (coe v6)
                (coe du_sucLoc_80 (coe v3))
                (coe
                   d_writeLoc_1008 (coe v0) (coe v4) (coe v3)
                   (coe
                      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26)
                      (coe (0 :: Integer))))
                (coe
                   v1 v4 v3
                   (coe
                      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer)))
                   (coe C_pw'45'lit_3404) v5))
-- Once.CCC.Machine.SMCore.AbstractExec.writeTyped-keeps
d_writeTyped'45'keeps_3464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 -> ()) ->
  (T_LocState_548 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_3396 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> AgdaAny -> AgdaAny
d_writeTyped'45'keeps_3464 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_writeTyped'45'keeps_3464 v0 v2 v3 v4 v5 v6 v7
du_writeTyped'45'keeps_3464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_3396 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_548 -> AgdaAny -> AgdaAny
du_writeTyped'45'keeps_3464 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      MAlonzo.Code.Once.Spec.Type.C_var_16 v7 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_writeTyped'45'keeps_3464 (coe v0) (coe v1) (coe v8) (coe v10)
                    (coe du_offsetLoc_90 (coe v4) (coe du_tsize_3276 (coe v7)))
                    (coe
                       d_writeTyped_3342 (coe v0) (coe v7) (coe v9) (coe v4) (coe v5))
                    (coe
                       du_writeTyped'45'keeps_3464 (coe v0) (coe v1) (coe v7) (coe v9)
                       (coe v4) (coe v5) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
               -> coe
                    du_zeros'45'keeps_3424 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_3276 (coe v7)) (coe du_tsize_3276 (coe v8)))
                       (coe du_tsize_3276 (coe v7)))
                    (coe
                       du_offsetLoc_90 (coe v4)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_3276 (coe v7))))
                    (coe
                       d_writeTyped_3342 (coe v0) (coe v7) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1008 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer)))))
                    (coe
                       du_writeTyped'45'keeps_3464 (coe v0) (coe v1) (coe v7) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1008 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer))))
                       (coe
                          v1 v5 v4 (coe C_SV'45'Tag_70 (coe (0 :: Integer)))
                          (coe C_pw'45'tag_3408) v6))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
               -> coe
                    du_zeros'45'keeps_3424 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_3276 (coe v7)) (coe du_tsize_3276 (coe v8)))
                       (coe du_tsize_3276 (coe v8)))
                    (coe
                       du_offsetLoc_90 (coe v4)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_3276 (coe v8))))
                    (coe
                       d_writeTyped_3342 (coe v0) (coe v8) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1008 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer)))))
                    (coe
                       du_writeTyped'45'keeps_3464 (coe v0) (coe v1) (coe v8) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1008 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer))))
                       (coe
                          v1 v5 v4 (coe C_SV'45'Tag_70 (coe (1 :: Integer)))
                          (coe C_pw'45'tag_3408) v6))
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
             (coe C_pw'45'lit_3404) v6
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             v1 v5 v4
             (coe
                C_SV'45'Lit_74 (coe v2)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v3))
             (coe C_pw'45'lit_3404) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.structured-pure-sigop-output
d_structured'45'pure'45'sigop'45'output_3616 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> T_StoredValue_64
d_structured'45'pure'45'sigop'45'output_3616 ~v0 ~v1 ~v2 ~v3 v4
  = du_structured'45'pure'45'sigop'45'output_3616 v4
du_structured'45'pure'45'sigop'45'output_3616 ::
  T_LocState_548 -> T_StoredValue_64
du_structured'45'pure'45'sigop'45'output_3616 v0
  = coe du_readReg_164 (coe d_regs_566 (coe v0)) (coe C_Output_58)
-- Once.CCC.Machine.SMCore.AbstractExec.decode-at
d_decode'45'at_3624 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  T_StoredValue_64 -> T_LocState_548 -> Maybe AgdaAny
d_decode'45'at_3624 ~v0 v1 v2 v3 v4
  = du_decode'45'at_3624 v1 v2 v3 v4
du_decode'45'at_3624 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  T_StoredValue_64 -> T_LocState_548 -> Maybe AgdaAny
du_decode'45'at_3624 v0 v1 v2 v3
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
                         -> coe du_readTyped_3288 (coe v0) (coe v11) (coe v3)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v9 v10
                  -> case coe v2 of
                       C_SV'45'Ptr_68 v11
                         -> coe du_readTyped_3288 (coe v0) (coe v11) (coe v3)
                       _ -> coe v4
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.events-at-arg
d_events'45'at'45'arg_3646 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_events'45'at'45'arg_3646 ~v0 v1 ~v2 v3 v4
  = du_events'45'at'45'arg_3646 v1 v3 v4
du_events'45'at'45'arg_3646 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_events'45'at'45'arg_3646 v0 v1 v2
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
d_machine'45'events_3660 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_machine'45'events_3660 ~v0 v1 ~v2 v3 v4
  = du_machine'45'events_3660 v1 v3 v4
du_machine'45'events_3660 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_machine'45'events_3660 v0 v1 v2
  = coe
      du_events'45'at'45'arg_3646 (coe v0) (coe v1)
      (coe
         du_decode'45'at_3624 (coe v0)
         (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v1))
         (coe du_readReg_164 (coe d_regs_566 (coe v2)) (coe C_Input1_56))
         (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-ans-at
d_call'45'sigop'45'ans'45'at_3672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Maybe AgdaAny -> T_StoredValue_64
d_call'45'sigop'45'ans'45'at_3672 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_SV'45'Lit_74 (coe v2) (coe v5)
             (coe
                MAlonzo.Code.Once.IR.Semantics.Boundary.du_atTarget_62
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_190 (coe v0))
                (coe v2)
                (coe
                   MAlonzo.Code.Once.IR.Semantics.Trace.d_answer_208
                   (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_138 (coe v0))
                   (d_ev'45'log_574 (coe v4))
                   (coe
                      MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
                      (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)) (coe v1)
                      (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3)) (coe v2))
                   v6 v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_unit'45'storedvalue_3148
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-ans
d_call'45'sigop'45'ans_3702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  T_StoredValue_64
d_call'45'sigop'45'ans_3702 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           d_call'45'sigop'45'ans'45'at_3672 (coe v0) (coe v1) (coe v2)
                           (coe v3) (coe v4) (coe v5) (coe v9)
                           (coe
                              du_decode'45'at_3624 (coe v1)
                              (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3))
                              (coe du_readReg_164 (coe d_regs_566 (coe v4)) (coe C_Input1_56))
                              (coe v4))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe seq (coe v8) (coe du_unit'45'storedvalue_3148)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-dec
d_call'45'sigop'45'dec_3724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_call'45'sigop'45'dec_3724 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.Contract.d__'8712'K'63'__106
      (MAlonzo.Code.Once.IR.Semantics.Trace.d_callKey_180
         (coe
            MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
            (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)) (coe v1)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3)) (coe v2)))
      (MAlonzo.Code.Once.IR.Semantics.Trace.d_calls_196
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_138 (coe v0)))
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-val
d_call'45'sigop'45'val_3736 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 -> T_StoredValue_64
d_call'45'sigop'45'val_3736 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_call'45'sigop'45'ans_3702 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v6)
             (coe
                d_call'45'sigop'45'dec_3724 (coe v0) (coe v1) (coe v2) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_readReg_164 (coe d_regs_566 (coe v4)) (coe C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-output
d_call'45'sigop'45'output_3752 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> T_StoredValue_64
d_call'45'sigop'45'output_3752 v0 v1 v2 v3 v4
  = coe
      d_call'45'sigop'45'val_3736 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4)
      (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-output
d_pure'45'sigop'45'output_3764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> T_StoredValue_64
d_pure'45'sigop'45'output_3764 v0 v1 v2 v3 v4
  = coe
      d_pure'45'sigop'45'out'45'aux_3794 (coe v0) (coe v1) (coe v2)
      (coe v3) (coe v4)
      (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v2))
      (coe
         du_sv'45'as'45'loc_1558
         (coe du_readReg_164 (coe d_regs_566 (coe v4)) (coe C_Input1_56)))
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-out-val
d_pure'45'sigop'45'out'45'val_3770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe AgdaAny -> T_StoredValue_64
d_pure'45'sigop'45'out'45'val_3770 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_res'45'sv_3774 (coe v2) (coe v4)
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_186 (coe v0)) v3
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_190
                   (coe v0))
                v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_unit'45'storedvalue_3148
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.res-sv
d_res'45'sv_3774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
d_res'45'sv_3774 ~v0 v1 v2 v3 = du_res'45'sv_3774 v1 v2 v3
du_res'45'sv_3774 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
du_res'45'sv_3774 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe du_unit'45'storedvalue_3148
      MAlonzo.Code.Once.Res.C_returns_12 v3
        -> coe C_SV'45'Lit_74 (coe v0) (coe v1) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-out-aux
d_pure'45'sigop'45'out'45'aux_3794 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64
d_pure'45'sigop'45'out'45'aux_3794 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> coe
                    d_pure'45'sigop'45'out'45'val_3770 (coe v0) (coe v1) (coe v2)
                    (coe v3) (coe v7)
                    (coe du_readTyped_3288 (coe v1) (coe v8) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    d_pure'45'sigop'45'out'45'val_3770 (coe v0) (coe v1) (coe v2)
                    (coe v3) (coe v7)
                    (coe
                       du_readReg'45'typed_3222 (coe v1)
                       (coe du_readReg_164 (coe d_regs_566 (coe v4)) (coe C_Input1_56)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_structured'45'pure'45'sigop'45'output_3616 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-output-of
d_exec'45'sigop'45'output'45'of_3830 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> T_StoredValue_64
d_exec'45'sigop'45'output'45'of_3830 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             d_pure'45'sigop'45'output_3764 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe du_unit'45'storedvalue_3148
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe du_unit'45'storedvalue_3148
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             d_call'45'sigop'45'output_3752 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-events-of
d_sigop'45'events'45'of_3844 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_sigop'45'events'45'of_3844 ~v0 v1 ~v2 v3 v4 v5
  = du_sigop'45'events'45'of_3844 v1 v3 v4 v5
du_sigop'45'events'45'of_3844 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_sigop'45'events'45'of_3844 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe du_machine'45'events_3660 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe du_machine'45'events_3660 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe du_machine'45'events_3660 (coe v0) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-events
d_sigop'45'events_3862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_sigop'45'events_3862 ~v0 v1 ~v2 v3 v4
  = du_sigop'45'events_3862 v1 v3 v4
du_sigop'45'events_3862 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_sigop'45'events_3862 v0 v1 v2
  = coe
      du_sigop'45'events'45'of_3844 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-output
d_exec'45'sigop'45'output_3872 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> T_StoredValue_64
d_exec'45'sigop'45'output_3872 v0 v1 v2 v3 v4
  = coe
      d_exec'45'sigop'45'output'45'of_3830 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v3)) (coe v3)
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.unread?
d_unread'63'_3880 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> Maybe AgdaAny -> Bool
d_unread'63'_3880 ~v0 ~v1 v2 = du_unread'63'_3880 v2
du_unread'63'_3880 :: Maybe AgdaAny -> Bool
du_unread'63'_3880 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-faults-of
d_exec'45'sigop'45'faults'45'of_3886 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
d_exec'45'sigop'45'faults'45'of_3886 ~v0 v1 ~v2 v3 v4 v5
  = du_exec'45'sigop'45'faults'45'of_3886 v1 v3 v4 v5
du_exec'45'sigop'45'faults'45'of_3886 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
du_exec'45'sigop'45'faults'45'of_3886 v0 v1 v2 v3
  = coe
      seq (coe v1)
      (coe
         du_unread'63'_3880
         (coe
            du_decode'45'at_3624 (coe v0)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v2))
            (coe du_readReg_164 (coe d_regs_566 (coe v3)) (coe C_Input1_56))
            (coe v3)))
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-faults
d_exec'45'sigop'45'faults_3908 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
d_exec'45'sigop'45'faults_3908 ~v0 v1 ~v2 v3 v4
  = du_exec'45'sigop'45'faults_3908 v1 v3 v4
du_exec'45'sigop'45'faults_3908 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
du_exec'45'sigop'45'faults_3908 v0 v1 v2
  = coe
      du_exec'45'sigop'45'faults'45'of_3886 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-halts-of
d_exec'45'sigop'45'halts'45'of_3918 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
d_exec'45'sigop'45'halts'45'of_3918 ~v0 v1 ~v2 v3 v4 v5
  = du_exec'45'sigop'45'halts'45'of_3918 v1 v3 v4 v5
du_exec'45'sigop'45'halts'45'of_3918 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
du_exec'45'sigop'45'halts'45'of_3918 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             du_exec'45'sigop'45'faults'45'of_3886 (coe v0) (coe v1) (coe v2)
             (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe
             du_exec'45'sigop'45'faults'45'of_3886 (coe v0)
             (coe MAlonzo.Code.Once.SigOp.Info.C_Emits_64) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             du_exec'45'sigop'45'faults'45'of_3886 (coe v0) (coe v1) (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-halts
d_exec'45'sigop'45'halts_3938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
d_exec'45'sigop'45'halts_3938 ~v0 v1 ~v2 v3 v4
  = du_exec'45'sigop'45'halts_3938 v1 v3 v4
du_exec'45'sigop'45'halts_3938 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
du_exec'45'sigop'45'halts_3938 v0 v1 v2
  = coe
      du_exec'45'sigop'45'halts'45'of_3918 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.res-just
d_res'45'just_3946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> MAlonzo.Code.Once.Res.T_Res_6 -> Maybe AgdaAny
d_res'45'just_3946 ~v0 ~v1 v2 = du_res'45'just_3946 v2
du_res'45'just_3946 ::
  MAlonzo.Code.Once.Res.T_Res_6 -> Maybe AgdaAny
du_res'45'just_3946 v0
  = case coe v0 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.Res.C_returns_12 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-ans-at
d_call'45'ans'45'at_3956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe AgdaAny -> Maybe AgdaAny
d_call'45'ans'45'at_3956 v0 v1 v2 v3 v4 v5 v6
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
                                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_190
                                        (coe v0))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.IR.Semantics.Trace.d_answer_208
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_138
                                           (coe v0))
                                        (d_ev'45'log_574 (coe v4))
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
d_pure'45'ans'45'at_3984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny -> Maybe AgdaAny
d_pure'45'ans'45'at_3984 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_res'45'just_3946
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_186 (coe v0)) v3
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_190
                   (coe v0))
                v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-answer-of
d_sigop'45'answer'45'of_3996 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Maybe AgdaAny
d_sigop'45'answer'45'of_3996 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             d_pure'45'ans'45'at_3984 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_decode'45'at_3624 (coe v1)
                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4))
                (coe du_readReg_164 (coe d_regs_566 (coe v5)) (coe C_Input1_56))
                (coe v5))
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             d_call'45'ans'45'at_3956 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
             (coe
                d_call'45'sigop'45'dec_3724 (coe v0) (coe v1) (coe v2) (coe v4))
             (coe
                du_decode'45'at_3624 (coe v1)
                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4))
                (coe du_readReg_164 (coe d_regs_566 (coe v5)) (coe C_Input1_56))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-answer
d_sigop'45'answer_4010 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Maybe AgdaAny
d_sigop'45'answer_4010 v0 v1 v2 v3 v4
  = coe
      d_sigop'45'answer'45'of_3996 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v3)) (coe v3)
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-at
d_sigop'45'store'45'at_4018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> T_LocState_548 -> T_LocState_548
d_sigop'45'store'45'at_4018 v0 v1 v2 v3 v4 v5
  = if coe v2
      then case coe v3 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                      -> coe
                           d_writeTyped_3342 (coe v0) (coe v1) (coe v7) (coe v6) (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v5
-- Once.CCC.Machine.SMCore.AbstractExec.arg-words
d_arg'45'words_4038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Integer
d_arg'45'words_4038 ~v0 v1 v2 = du_arg'45'words_4038 v1 v2
du_arg'45'words_4038 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Integer
du_arg'45'words_4038 v0 v1
  = let v2 = 0 :: Integer in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
                  -> coe du_tsize_3276 (coe v0)
                _ -> coe v2
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
                  -> coe du_tsize_3276 (coe v0)
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.ans-words
d_ans'45'words_4044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
d_ans'45'words_4044 ~v0 v1 = du_ans'45'words_4044 v1
du_ans'45'words_4044 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
du_ans'45'words_4044 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_in'45'memory'63'_2934 (coe v0)) (coe du_tsize_3276 (coe v0))
      (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-gate
d_sigop'45'gate_4052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_AllocState_642 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> Bool
d_sigop'45'gate_4052 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         d_range'45'ok_1890 (coe v0)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
               (coe d_current'45'frame_748 (coe v3))
               (coe d_frame'45'slots_752 (coe v3)))
            (coe d_saved'45'frames_750 (coe v3)))
         (coe
            du_arg'45'words_4038 (coe v1)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4)))
         (coe du_readReg_164 (coe d_regs_566 (coe v5)) (coe C_Input1_56)))
      (coe
         d_ans'45'ok_1918 (coe v0)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
               (coe d_current'45'frame_748 (coe v3))
               (coe d_frame'45'slots_752 (coe v3)))
            (coe d_saved'45'frames_750 (coe v3)))
         (coe du_ans'45'words_4044 (coe v2))
         (coe du_readReg_164 (coe d_regs_566 (coe v5)) (coe C_Output_58)))
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store
d_sigop'45'store_4068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> T_LocState_548
d_sigop'45'store_4068 v0 v1 v2 v3 v4
  = coe
      d_sigop'45'store'45'at_4018 (coe v0) (coe v2)
      (coe d_in'45'memory'63'_2934 (coe v2))
      (coe
         du_sv'45'as'45'loc_1558
         (coe du_readReg_164 (coe d_regs_566 (coe v4)) (coe C_Output_58)))
      (coe
         d_sigop'45'answer_4010 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe v4))
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-keeps
d_sigop'45'store'45'keeps_4092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 -> ()) ->
  (T_LocState_548 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_3396 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> AgdaAny -> AgdaAny
d_sigop'45'store'45'keeps_4092 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_sigop'45'store'45'keeps_4092 v0 v2 v3 v4 v5 v6 v7
du_sigop'45'store'45'keeps_4092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_3396 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 -> AgdaAny -> AgdaAny
du_sigop'45'store'45'keeps_4092 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_go_4116 (coe v0) (coe v1) (coe v3) (coe v5) (coe v6)
      (coe d_in'45'memory'63'_2934 (coe v3))
      (coe
         du_sv'45'as'45'loc_1558
         (coe du_readReg_164 (coe d_regs_566 (coe v5)) (coe C_Output_58)))
      (coe
         d_sigop'45'answer_4010 (coe v0) (coe v2) (coe v3) (coe v4)
         (coe v5))
-- Once.CCC.Machine.SMCore.AbstractExec._.go
d_go_4116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 -> ()) ->
  (T_LocState_548 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_3396 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  AgdaAny ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> AgdaAny
d_go_4116 v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_go_4116 v0 v2 v4 v6 v7 v8 v9 v10
du_go_4116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_3396 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LocState_548 ->
  AgdaAny ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> AgdaAny
du_go_4116 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v5
      then case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
                      -> coe
                           du_writeTyped'45'keeps_3464 (coe v0) (coe v1) (coe v2) (coe v9)
                           (coe v8) (coe v3) (coe v4)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v4
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-id
d_sigop'45'store'45'id_4132 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'store'45'id_4132 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.go
d_go_4148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_548 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_4148 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.lit-value
d_lit'45'value_4154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 -> AgdaAny -> AgdaAny
d_lit'45'value_4154 v0 ~v1 v2 v3 = du_lit'45'value_4154 v0 v2 v3
du_lit'45'value_4154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 -> AgdaAny -> AgdaAny
du_lit'45'value_4154 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.Type.C_fits'45'int_26
        -> coe
             MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
             (coe
                mulInt (coe (8 :: Integer))
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_frame'45'word_118 (coe v0)))
             (coe v2)
      MAlonzo.Code.Once.Type.C_fits'45'float_28
        -> coe
             MAlonzo.Code.Once.Float.Word.d_round_58
             (coe
                MAlonzo.Code.Once.CCC.FrameSemantics.d_float'45'format_136
                (coe v0))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.heapRefOf
d_heapRefOf_4160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Maybe Integer
d_heapRefOf_4160 ~v0 v1 = du_heapRefOf_4160 v1
du_heapRefOf_4160 :: T_StoredValue_64 -> Maybe Integer
du_heapRefOf_4160 v0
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
d_freeAtMem_4164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_freeAtMem_4164 ~v0 v1 v2 = du_freeAtMem_4164 v1 v2
du_freeAtMem_4164 ::
  Maybe Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_freeAtMem_4164 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_clearBlock_982 (coe v1) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeAtMark
d_freeAtMark_4172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> (Integer -> Bool) -> Integer -> Bool
d_freeAtMark_4172 ~v0 v1 v2 v3 = du_freeAtMark_4172 v1 v2 v3
du_freeAtMark_4172 ::
  Maybe Integer -> (Integer -> Bool) -> Integer -> Bool
du_freeAtMark_4172 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe eqInt (coe v2) (coe v3)) (coe v1 v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem
d_freeMem_4184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_freeMem_4184 ~v0 v1 v2 = du_freeMem_4184 v1 v2
du_freeMem_4184 ::
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_freeMem_4184 v0 v1
  = coe du_freeAtMem_4164 (coe du_heapRefOf_4160 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeMark
d_freeMark_4190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> (Integer -> Bool) -> Integer -> Bool
d_freeMark_4190 ~v0 v1 v2 = du_freeMark_4190 v1 v2
du_freeMark_4190 ::
  T_StoredValue_64 -> (Integer -> Bool) -> Integer -> Bool
du_freeMark_4190 v0 v1
  = coe du_freeAtMark_4172 (coe du_heapRefOf_4160 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-keeps
d_freeMem'45'keeps_4204 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_freeMem'45'keeps_4204 ~v0 ~v1 v2 ~v3 v4 v5 v6
  = du_freeMem'45'keeps_4204 v2 v4 v5 v6
du_freeMem'45'keeps_4204 ::
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> AgdaAny
du_freeMem'45'keeps_4204 v0 v1 v2 v3
  = coe
      du_at_4232 (coe v1) (coe v2) (coe v3)
      (coe du_heapRefOf_4160 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.clear
d_clear_4228 ::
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
d_clear_4228 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9
  = du_clear_4228 v5 v6 v9
du_clear_4228 ::
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> AgdaAny
du_clear_4228 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe seq (coe v4) (coe v0)
             else coe seq (coe v4) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_4232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> Maybe Integer -> AgdaAny
d_at_4232 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 = du_at_4232 v4 v5 v6 v7
du_at_4232 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> Maybe Integer -> AgdaAny
du_at_4232 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             du_clear_4228 (coe v1) (coe v2)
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
d_freeMem'45'just_4244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'just_4244 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.clear-no
d_clear'45'no_4266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'no_4266 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.≡ᵇ-false
d_'8801''7495''45'false_4276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'8801''7495''45'false_4276 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.∨-false
d_'8744''45'false_4288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'false_4288 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-miss
d_freeMem'45'miss_4298 ::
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
d_freeMem'45'miss_4298 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-unmarked
d_freeMem'45'unmarked_4318 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'unmarked_4318 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_4336 ::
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
d_at_4336 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMark-mono
d_freeMark'45'mono_4348 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMark'45'mono_4348 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.∨-true
d_'8744''45'true_4366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'true_4366 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_4372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_4372 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeBlock
d_freeBlock_4376 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  T_LocState_548 ->
  T_AllocState_642 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_freeBlock_4376 ~v0 v1 v2 v3 = du_freeBlock_4376 v1 v2 v3
du_freeBlock_4376 ::
  T_StoredValue_64 ->
  T_LocState_548 ->
  T_AllocState_642 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_freeBlock_4376 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         C_mkLocState_580 (coe d_regs_566 (coe v1))
         (coe d_stackMem_568 (coe v1))
         (coe du_freeMem_4184 (coe v0) (coe d_heapMem_570 (coe v1)))
         (coe d_halted_572 (coe v1)) (coe d_ev'45'log_574 (coe v1))
         (coe d_left_576 (coe v1)) (coe d_faulted_578 (coe v1)))
      (coe
         C_mkAllocState_762 (coe d_current'45'frame_748 (coe v2))
         (coe d_saved'45'frames_750 (coe v2))
         (coe d_frame'45'slots_752 (coe v2))
         (coe d_next'45'slot_754 (coe v2))
         (coe d_next'45'heap'45'ref_756 (coe v2))
         (coe d_block'45'size_758 (coe v2))
         (coe du_freeMark_4190 (coe v0) (coe d_freed_760 (coe v2))))
-- Once.CCC.Machine.SMCore.AbstractExec.reg-in
d_reg'45'in_4384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> Bool
d_reg'45'in_4384 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Output_58 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Gp_60 v2
        -> coe
             ltInt (coe v2)
             (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'gp_122 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.reg-rd
d_reg'45'rd_4388 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_548 -> T_AbstractReg_54 -> Bool
d_reg'45'rd_4388 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_reg'45'in_4384 (coe v0) (coe v2))
      (coe du_reg'45'ok_194 (coe d_regs_566 (coe v1)) (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.place-rd
d_place'45'rd_4394 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Place_2712 -> T_LocState_548 -> Bool
d_place'45'rd_4394 v0 v1 v2
  = case coe v1 of
      C_p'45'slot_2714 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_p'45'at_2716 v3 v4
        -> coe d_reg'45'rd_4388 (coe v0) (coe v2) (coe v3)
      C_p'45'rec_2718 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.src-rd
d_src'45'rd_4404 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_2720 -> T_LocState_548 -> Bool
d_src'45'rd_4404 v0 v1 v2
  = case coe v1 of
      C_s'45'reg_2722 v3
        -> coe d_reg'45'rd_4388 (coe v0) (coe v2) (coe v3)
      C_s'45'word_2724 v3
        -> coe d_place'45'rd_4394 (coe v0) (coe v3) (coe v2)
      C_s'45'addr'45'slot_2726 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'addr'45'at_2728 v3 v4
        -> coe d_reg'45'rd_4388 (coe v0) (coe v2) (coe v3)
      C_s'45'tag_2730 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'const_2736 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'code_2738 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.load-ok?
d_load'45'ok'63'_4426 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_2720 -> T_AbstractReg_54 -> T_LocState_548 -> Bool
d_load'45'ok'63'_4426 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_src'45'rd_4404 (coe v0) (coe v1) (coe v3))
      (coe d_reg'45'in_4384 (coe v0) (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.store-ok?
d_store'45'ok'63'_4434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> T_Place_2712 -> T_LocState_548 -> Bool
d_store'45'ok'63'_4434 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_reg'45'rd_4388 (coe v0) (coe v3) (coe v1))
      (coe d_place'45'rd_4394 (coe v0) (coe v2) (coe v3))
-- Once.CCC.Machine.SMCore.AbstractExec.reg-guard
d_reg'45'guard_4442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> T_LocState_548 -> T_LocState_548 -> T_LocState_548
d_reg'45'guard_4442 ~v0 v1 = du_reg'45'guard_4442 v1
du_reg'45'guard_4442 ::
  Bool -> T_LocState_548 -> T_LocState_548 -> T_LocState_548
du_reg'45'guard_4442 v0
  = if coe v0
      then coe (\ v1 v2 -> v2)
      else coe
             (\ v1 v2 ->
                coe
                  C_mkLocState_580 (coe d_regs_566 (coe v1))
                  (coe d_stackMem_568 (coe v1)) (coe d_heapMem_570 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_574 (coe v1)) (coe d_left_576 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
-- Once.CCC.Machine.SMCore.AbstractExec.load-src
d_load'45'src_4452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_2720 ->
  T_AbstractReg_54 ->
  T_LocState_548 -> T_AllocState_642 -> T_LocState_548
d_load'45'src_4452 v0 v1
  = case coe v1 of
      C_s'45'reg_2722 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_580
                  (coe
                     du_writeReg_176 (d_regs_566 (coe v4)) v3
                     (coe du_readReg_164 (coe d_regs_566 (coe v4)) (coe v2)))
                  (coe d_stackMem_568 (coe v4)) (coe d_heapMem_570 (coe v4))
                  (coe d_halted_572 (coe v4)) (coe d_ev'45'log_574 (coe v4))
                  (coe d_left_576 (coe v4)) (coe d_faulted_578 (coe v4)))
      C_s'45'word_2724 v2
        -> case coe v2 of
             C_p'45'slot_2714 v3
               -> coe
                    (\ v4 v5 v6 ->
                       coe
                         du_exec'45'load'45'with'45'value_1666 v4
                         (coe
                            du_readLoc_826 (coe v5)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                               (coe d_current'45'frame_748 (coe v6)) (coe v3)))
                         v5)
             C_p'45'at_2716 v3 v4
               -> coe
                    (\ v5 v6 v7 ->
                       coe
                         du_exec'45'load'45'at'45'resolved_1700 v4 v5
                         (d_frame'45'gate_1824
                            (coe v0) (coe v7) (coe v4)
                            (coe
                               du_sv'45'as'45'loc_1558
                               (coe du_readReg_164 (coe d_regs_566 (coe v6)) (coe v3))))
                         v6)
             C_p'45'rec_2718 v3
               -> coe
                    (\ v4 v5 v6 ->
                       coe
                         du_exec'45'load'45'via'45'resolved_1678 v4
                         (coe du_rec'45'gate_1818 (coe v6) (coe v3)) v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_s'45'addr'45'slot_2726 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_580
                  (coe
                     du_writeReg_176 (d_regs_566 (coe v4)) v3
                     (coe
                        C_SV'45'Ptr_68
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                           (coe d_current'45'frame_748 (coe v5)) (coe v2))))
                  (coe d_stackMem_568 (coe v4)) (coe d_heapMem_570 (coe v4))
                  (coe d_halted_572 (coe v4)) (coe d_ev'45'log_574 (coe v4))
                  (coe d_left_576 (coe v4)) (coe d_faulted_578 (coe v4)))
      C_s'45'addr'45'at_2728 v2 v3
        -> coe
             (\ v4 v5 v6 ->
                coe
                  du_exec'45'addr'45'at'45'resolved_1764 v4
                  (d_block'45'size_758 (coe v6)) v3
                  (coe
                     du_heap'45'gate_1844
                     (coe
                        du_sv'45'as'45'loc_1558
                        (coe du_readReg_164 (coe d_regs_566 (coe v5)) (coe v2))))
                  v5)
      C_s'45'tag_2730 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_580
                  (coe
                     du_writeReg_176 (d_regs_566 (coe v4)) v3
                     (coe C_SV'45'Tag_70 (coe v2)))
                  (coe d_stackMem_568 (coe v4)) (coe d_heapMem_570 (coe v4))
                  (coe d_halted_572 (coe v4)) (coe d_ev'45'log_574 (coe v4))
                  (coe d_left_576 (coe v4)) (coe d_faulted_578 (coe v4)))
      C_s'45'const_2736 v2 v3 v4
        -> coe
             (\ v5 v6 v7 ->
                coe
                  C_mkLocState_580
                  (coe
                     du_writeReg_176 (d_regs_566 (coe v6)) v5
                     (coe
                        C_SV'45'Lit_74 (coe v2) (coe v3)
                        (coe du_lit'45'value_4154 (coe v0) (coe v3) (coe v4))))
                  (coe d_stackMem_568 (coe v6)) (coe d_heapMem_570 (coe v6))
                  (coe d_halted_572 (coe v6)) (coe d_ev'45'log_574 (coe v6))
                  (coe d_left_576 (coe v6)) (coe d_faulted_578 (coe v6)))
      C_s'45'code_2738 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_580
                  (coe
                     du_writeReg_176 (d_regs_566 (coe v4)) v3
                     (coe C_SV'45'Code_76 (coe v2)))
                  (coe d_stackMem_568 (coe v4)) (coe d_heapMem_570 (coe v4))
                  (coe d_halted_572 (coe v4)) (coe d_ev'45'log_574 (coe v4))
                  (coe d_left_576 (coe v4)) (coe d_faulted_578 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.store-place
d_store'45'place_4532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_Place_2712 ->
  T_LocState_548 -> T_AllocState_642 -> T_LocState_548
d_store'45'place_4532 v0 v1 v2 v3 v4
  = case coe v2 of
      C_p'45'slot_2714 v5
        -> coe
             d_writeLoc_1008 (coe v0) (coe v3)
             (coe
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                (coe d_current'45'frame_748 (coe v4)) (coe v5))
             (coe du_readReg_164 (coe d_regs_566 (coe v3)) (coe v1))
      C_p'45'at_2716 v5 v6
        -> coe
             d_exec'45'store'45'at'45'resolved_1734 v0
             (\ v7 ->
                coe
                  MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                  (coe d_freed_760 v4 v7) (coe (0 :: Integer))
                  (coe d_block'45'size_758 v4 v7))
             v6
             (d_frame'45'gate_1824
                (coe v0) (coe v4) (coe v6)
                (coe
                   du_sv'45'as'45'loc_1558
                   (coe du_readReg_164 (coe d_regs_566 (coe v3)) (coe v5))))
             (coe du_readReg_164 (coe d_regs_566 (coe v3)) (coe v1)) v3
      C_p'45'rec_2718 v5
        -> coe
             d_exec'45'store'45'via'45'resolved_1690 v0
             (coe du_rec'45'gate_1818 (coe v4) (coe v5))
             (coe du_readReg_164 (coe d_regs_566 (coe v3)) (coe v1)) v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-abstract
d_exec'45'abstract_4560 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_2740 ->
  T_LocState_548 ->
  T_AllocState_642 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_4560 v0 v1 v2 v3
  = case coe v1 of
      C_instr'45'load_2742 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_reg'45'guard_4442
                (d_load'45'ok'63'_4426 (coe v0) (coe v4) (coe v5) (coe v2)) v2
                (coe d_load'45'src_4452 v0 v4 v5 v2 v3))
             (coe v3)
      C_instr'45'store_2744 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_reg'45'guard_4442
                (d_store'45'ok'63'_4434 (coe v0) (coe v4) (coe v5) (coe v2)) v2
                (d_store'45'place_4532
                   (coe v0) (coe v4) (coe v5) (coe v2) (coe v3)))
             (coe v3)
      C_instr'45'call'45'closure_2746
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'sigop_2752 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_580
                (coe
                   du_writeReg_176 (d_regs_566 (coe v2)) (coe C_Output_58)
                   (d_exec'45'sigop'45'output_3872
                      (coe v0) (coe v4) (coe v5) (coe v6) (coe v2)))
                (coe
                   d_stackMem_568
                   (coe
                      d_sigop'45'store_4068 (coe v0) (coe v4) (coe v5) (coe v6)
                      (coe v2)))
                (coe
                   d_heapMem_570
                   (coe
                      d_sigop'45'store_4068 (coe v0) (coe v4) (coe v5) (coe v6)
                      (coe v2)))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe du_exec'45'sigop'45'halts_3938 (coe v4) (coe v6) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         d_sigop'45'gate_4052 (coe v0) (coe v4) (coe v5) (coe v3) (coe v6)
                         (coe v2))))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe d_ev'45'log_574 (coe v2))
                   (coe du_sigop'45'events_3862 (coe v4) (coe v6) (coe v2)))
                (coe d_left_576 (coe v2))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe du_exec'45'sigop'45'faults_3908 (coe v4) (coe v6) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe
                            d_sigop'45'gate_4052 (coe v0) (coe v4) (coe v5) (coe v3) (coe v6)
                            (coe v2)))
                      (coe d_faulted_578 (coe v2)))))
             (coe v3)
      C_instr'45'save'45'closure'45'reg_2754
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'alloc'45'heap_2756 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_580
                (coe
                   du_writeReg_176 (d_regs_566 (coe v2)) (coe C_Output_58)
                   (coe
                      C_SV'45'Ptr_68
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                            (coe
                               MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                               (coe d_next'45'heap'45'ref_756 (coe v3)))))))
                (coe d_stackMem_568 (coe v2)) (coe d_heapMem_570 (coe v2))
                (coe d_halted_572 (coe v2)) (coe d_ev'45'log_574 (coe v2))
                (coe d_left_576 (coe v2)) (coe d_faulted_578 (coe v2)))
             (coe
                C_mkAllocState_762 (coe d_current'45'frame_748 (coe v3))
                (coe d_saved'45'frames_750 (coe v3))
                (coe d_frame'45'slots_752 (coe v3))
                (coe d_next'45'slot_754 (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                         (coe d_next'45'heap'45'ref_756 (coe v3)))))
                (coe
                   d_size'45'with_630 (coe v4)
                   (coe d_next'45'heap'45'ref_756 (coe v3))
                   (coe d_block'45'size_758 (coe v3)))
                (coe d_freed_760 (coe v3)))
      C_instr'45'reg'45'op_2758
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_exec'45'reg'45'op_596 (coe v2)) (coe v3)
      C_instr'45'ctrl_2760 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'free'45'heap_2762 v4
        -> coe
             du_freeBlock_4376
             (coe du_readReg_164 (coe d_regs_566 (coe v2)) (coe C_Input1_56))
             (coe v2) (coe v3)
      C_instr'45'room_2764 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace
d_exec'45'trace_4562 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_AbstractInstr_2740] ->
  T_LocState_548 ->
  T_AllocState_642 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'trace_4562 v0 v1 v2 v3
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> let v6 = d_halted_572 (coe v2) in
           coe
             (if coe v6
                then coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
                else coe
                       d_exec'45'trace_4562 (coe v0) (coe v5)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe d_exec'45'abstract_4560 (coe v0) (coe v4) (coe v2) (coe v3)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe d_exec'45'abstract_4560 (coe v0) (coe v4) (coe v2) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.load-pass
d_load'45'pass_4672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_2720 ->
  T_AbstractReg_54 ->
  T_LocState_548 ->
  T_AllocState_642 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'pass_4672 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.store-pass
d_store'45'pass_4694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_Place_2712 ->
  T_LocState_548 ->
  T_AllocState_642 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'pass_4694 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-true
d_guard'45'true_4714 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_LocState_548 ->
  T_LocState_548 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'true_4714 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-fault
d_guard'45'fault_4730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_LocState_548 ->
  T_LocState_548 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'fault_4730 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-keeps
d_guard'45'keeps_4750 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_548 -> ()) ->
  Bool ->
  T_LocState_548 -> T_LocState_548 -> AgdaAny -> AgdaAny -> AgdaAny
d_guard'45'keeps_4750 ~v0 ~v1 v2 ~v3 ~v4 v5 v6
  = du_guard'45'keeps_4750 v2 v5 v6
du_guard'45'keeps_4750 :: Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_guard'45'keeps_4750 v0 v1 v2 = if coe v0 then coe v2 else coe v1
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace-cons
d_exec'45'trace'45'cons_4784 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_2740 ->
  [T_AbstractInstr_2740] ->
  T_LocState_548 ->
  T_AllocState_642 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'cons_4784 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace-single
d_exec'45'trace'45'single_4830 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_2740 ->
  T_LocState_548 ->
  T_AllocState_642 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'single_4830 = erased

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

module MAlonzo.Code.Once.CCC.Machine.ListOpKeeps where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Memory.HeapAddress

-- Once.CCC.Machine.ListOpKeeps._.exec-abstract
d_exec'45'abstract_12 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_12 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6938
      (coe v0)
-- Once.CCC.Machine.ListOpKeeps._.linkRec
d_linkRec_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_linkRec_14 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_linkRec_6918 (coe v0) v1 v3
-- Once.CCC.Machine.ListOpKeeps._.linkVal
d_linkVal_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_linkVal_16 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_linkVal_6902 (coe v0)
-- Once.CCC.Machine.ListOpKeeps._.reg-guard
d_reg'45'guard_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_reg'45'guard_18 ~v0 = du_reg'45'guard_18
du_reg'45'guard_18 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_reg'45'guard_18
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_reg'45'guard_6784
-- Once.CCC.Machine.ListOpKeeps._.writeLoc
d_writeLoc_26 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_writeLoc_26 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1854 (coe v0)
-- Once.CCC.Machine.ListOpKeeps._.writeLocToHeap
d_writeLocToHeap_28 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_writeLocToHeap_28 ~v0 = du_writeLocToHeap_28
du_writeLocToHeap_28 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_writeLocToHeap_28
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeLocToHeap_1846
-- Once.CCC.Machine.ListOpKeeps._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_32 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'at'45'resolved_32 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'at'45'resolved_2646
      (coe v0)
-- Once.CCC.Machine.ListOpKeeps._.exec-store-in-block
d_exec'45'store'45'in'45'block_34 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'in'45'block_34 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'in'45'block_2636
      (coe v0)
-- Once.CCC.Machine.ListOpKeeps._.heap-gate
d_heap'45'gate_36 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_36 ~v0 = du_heap'45'gate_36
du_heap'45'gate_36 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_36
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_heap'45'gate_2756
-- Once.CCC.Machine.ListOpKeeps.Link.wl
d_wl_68 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wl_68 = erased
-- Once.CCC.Machine.ListOpKeeps.Link.inb
d_inb_112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Bool ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inb_112 = erased
-- Once.CCC.Machine.ListOpKeeps.Link.st
d_st_136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_st_136 = erased
-- Once.CCC.Machine.ListOpKeeps.Link.rg
d_rg_170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rg_170 = erased
-- Once.CCC.Machine.ListOpKeeps.Link.lv
d_lv_192 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lv_192 = erased
-- Once.CCC.Machine.ListOpKeeps.Link.lr
d_lr_218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lr_218 = erased
-- Once.CCC.Machine.ListOpKeeps.Link.link-keeps
d_link'45'keeps_246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_link'45'keeps_246 = erased
-- Once.CCC.Machine.ListOpKeeps.list-keeps
d_list'45'keeps_278 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_860 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_list'45'keeps_278 = erased
-- Once.CCC.Machine.ListOpKeeps.LinkOr.H
d_H_406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> ()
d_H_406 = erased
-- Once.CCC.Machine.ListOpKeeps.LinkOr.wl
d_wl_418 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_wl_418 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 = du_wl_418 v5 v6 v7 v8
du_wl_418 ::
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_wl_418 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v4
        -> coe
             seq (coe v4)
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v0 v1 v2 v3))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v4
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v0 v1 v2 v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v0 v1 v2 v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v4
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v0 v1 v2 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ListOpKeeps.LinkOr.inb
d_inb_462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Bool ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_inb_462 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 v7 v8 v9
  = du_inb_462 v2 v6 v7 v8 v9
du_inb_462 ::
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Bool ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_inb_462 v0 v1 v2 v3 v4
  = if coe v1
      then coe du_wl_418 erased (coe v4) (coe v2) (coe v3)
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v0 v4)
-- Once.CCC.Machine.ListOpKeeps.LinkOr.st
d_st_486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_st_486 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_st_486 v2 v6 v7 v8 v9 v10
du_st_486 ::
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_st_486 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v7 v8
               -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v0 v5)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v7
               -> coe
                    du_inb_462 erased
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.du_in'45'block'63'_2628
                       (coe v1)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                          (coe
                             MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90 (coe v7)
                             (coe v2))))
                    (coe
                       MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90 (coe v7)
                       (coe v2))
                    (coe v4) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v0 v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ListOpKeeps.LinkOr.rg
d_rg_520 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_rg_520 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 v7 ~v8 v9
  = du_rg_520 v2 v6 v7 v9
du_rg_520 ::
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_rg_520 v0 v1 v2 v3
  = if coe v1
      then coe v3
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v0 v2)
-- Once.CCC.Machine.ListOpKeeps.LinkOr.lv
d_lv_542 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_lv_542 v0 ~v1 v2 ~v3 ~v4 ~v5 v6 v7 v8 v9
  = du_lv_542 v0 v2 v6 v7 v8 v9
du_lv_542 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_lv_542 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_rg_520 erased
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_reg'45'rd_6690 (coe v0)
                (coe v4) (coe v2))
             (coe v4)
             (coe
                du_st_486 erased (coe v5)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3730)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_sv'45'as'45'loc_2404
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1066 (coe v4))
                      (coe v2)))
                (coe v6) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v1 v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ListOpKeeps.LinkOr.lr
d_lr_568 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_lr_568 v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10
  = du_lr_568 v0 v2 v6 v8 v9 v10
du_lr_568 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_lr_568 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_lv_542 (coe v0) erased (coe v2)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1656 (coe v4)
                (coe v6))
             (coe v4) (coe v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v1 v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ListOpKeeps.LinkOr.link-or
d_link'45'or_596 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_link'45'or_596 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9
  = du_link'45'or_596 v0 v6 v7 v8 v9
du_link'45'or_596 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_link'45'or_596 v0 v1 v2 v3 v4
  = coe
      du_lr_568 (coe v0) erased (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_rec'45'gate_2730 (coe v4)
         (coe v2))
      (coe v3)
      (coe
         (\ v5 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1576 v4 v5)
              (coe (0 :: Integer))
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1574 v4 v5)))
-- Once.CCC.Machine.ListOpKeeps.list-keepsᵃ
d_list'45'keeps'7491'_622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
   AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
   Integer ->
   (Integer -> Integer) ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_860 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_list'45'keeps'7491'_622 = erased
-- Once.CCC.Machine.ListOpKeeps.list-slot
d_list'45'slot_710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_860 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_list'45'slot_710 = erased

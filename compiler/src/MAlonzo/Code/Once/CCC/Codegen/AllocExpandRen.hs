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

module MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Memory.HeapAddress

-- Once.CCC.Codegen.AllocExpandRen.ref-of
d_ref'45'of_10 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 -> Integer
d_ref'45'of_10 ~v0 v1 = du_ref'45'of_10 v1
du_ref'45'of_10 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 -> Integer
du_ref'45'of_10 v0
  = coe
      MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v0))
-- Once.CCC.Codegen.AllocExpandRen.rhl
d_rhl_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
d_rhl_14 ~v0 v1 v2 = du_rhl_14 v1 v2
du_rhl_14 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
du_rhl_14 v0 v1
  = coe
      MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14
         (coe v0 (coe du_ref'45'of_10 (coe v1))))
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'offset_46 (coe v1))
-- Once.CCC.Codegen.AllocExpandRen.rloc
d_rloc_20 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rloc_20 ~v0 v1 v2 = du_rloc_20 v1 v2
du_rloc_20 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rloc_20 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
             (coe du_rhl_14 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRen.rv
d_rv_32 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rv_32 ~v0 v1 v2 = du_rv_32 v1 v2
du_rv_32 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rv_32 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68
             (coe du_rloc_20 (coe v0) (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v2 -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v2 v3 v4
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRen.blk
d_blk_52 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_blk_52 ~v0 v1 = du_blk_52 v1
du_blk_52 ::
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_blk_52 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68
      (coe
         MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
         (coe
            MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48
            (coe MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14 (coe v0))
            (coe (0 :: Integer))))
-- Once.CCC.Codegen.AllocExpandRen.rec-loc
d_rec'45'loc_56 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
d_rec'45'loc_56 ~v0 v1 = du_rec'45'loc_56 v1
du_rec'45'loc_56 ::
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
du_rec'45'loc_56 v0
  = coe
      MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14
         (coe (0 :: Integer)))
      (coe v0)
